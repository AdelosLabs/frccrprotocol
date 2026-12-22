//! Canonical read-back (docs/GUARD.md section 4): the exact bytes a wallet is about to commit, rendered as words that
//! can be read aloud.
//!
//! * Deterministic: the same action, contacts and language give the same text on every device.
//! * Exact: every amount is spelled out in full (lamports included), every count, slot and limit as a whole number.
//! * Injective on what the action does: two kinds that differ in any field render differently. Addresses, keys and
//!   other opaque bytes are never read as hexadecimal: a contact reads as its saved name, and every address as four
//!   check words from its hash, so someone reading along on another device can compare them.
//!   Fields that change nothing the owner decides (request id, next root) are summarised by four action-code words.
//!
//! Four check words carry 44 bits. A forger who can try 2^44 addresses can match the words of one chosen contact, so the
//! words confirm, and the saved name (looked up by the full address) decides: an address not in the contacts is always
//! said to be so. Voice is output only here: nothing listens for, stores or checks anyone's voice.

use frccr_core::{guard, Action, Expect, Kind, EXPECT_LAMPORTS};

const EN_WORDS: &str = include_str!("words/english.txt");
const ES_WORDS: &str = include_str!("words/spanish.txt");
const TAG_CHECK: &[u8] = b"frccr.v3.check-words\0";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang { En, Es }

/// The owner's saved names, by full address.
#[derive(Clone, Copy, Default)]
pub struct Contacts<'a>(pub &'a [([u8; 32], &'a str)]);

impl Contacts<'_> {
    fn name(&self, a: &[u8; 32]) -> Option<&str> { self.0.iter().find(|(k, _)| k == a).map(|(_, n)| *n) }
}

fn word(lang: Lang, k: usize) -> &'static str {
    static EN: std::sync::OnceLock<Vec<&'static str>> = std::sync::OnceLock::new();
    static ES: std::sync::OnceLock<Vec<&'static str>> = std::sync::OnceLock::new();
    let list = if lang == Lang::En { EN.get_or_init(|| EN_WORDS.lines().collect()) } else { ES.get_or_init(|| ES_WORDS.lines().collect()) };
    list.get(k).copied().unwrap_or("?")
}

/// Four words from the hash of `bytes` (44 bits): the same on every device for the same bytes.
pub fn check_words(lang: Lang, bytes: &[u8]) -> String {
    let h = solana_keccak(&[TAG_CHECK, bytes]);
    let bits = u64::from_be_bytes(h[..8].try_into().unwrap());
    (0..4).map(|k| word(lang, ((bits >> (53 - 11 * k)) & 0x7ff) as usize)).collect::<Vec<_>>().join(" ")
}

fn solana_keccak(parts: &[&[u8]]) -> [u8; 32] { frccr_core::guard::keccak(parts) }

// ---------------------------------------------------------------- numbers

const EN_ONES: [&str; 20] = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven",
    "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen"];
const EN_TENS: [&str; 10] = ["", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety"];
const EN_SCALE: [&str; 7] = ["", "thousand", "million", "billion", "trillion", "quadrillion", "quintillion"];

fn en_lt1000(n: u64) -> String {
    let (h, r) = (n / 100, n % 100);
    let mut out = Vec::new();
    if h > 0 { out.push(format!("{} hundred", EN_ONES[h as usize])); }
    if r > 0 || h == 0 {
        out.push(if r < 20 { EN_ONES[r as usize].to_string() }
                 else if r % 10 == 0 { EN_TENS[(r / 10) as usize].to_string() }
                 else { format!("{}-{}", EN_TENS[(r / 10) as usize], EN_ONES[(r % 10) as usize]) });
    }
    out.join(" ")
}

/// A whole number in English words (short scale).
pub fn en_number(n: u64) -> String {
    if n < 1000 { return en_lt1000(n); }
    let mut groups = Vec::new();
    let mut m = n;
    while m > 0 { groups.push(m % 1000); m /= 1000; }
    let mut out = Vec::new();
    for (k, g) in groups.iter().enumerate().rev() {
        if *g == 0 { continue; }
        out.push(if k == 0 { en_lt1000(*g) } else { format!("{} {}", en_lt1000(*g), EN_SCALE[k]) });
    }
    out.join(" ")
}

const ES_ONES: [&str; 30] = ["cero", "uno", "dos", "tres", "cuatro", "cinco", "seis", "siete", "ocho", "nueve", "diez", "once",
    "doce", "trece", "catorce", "quince", "dieciséis", "diecisiete", "dieciocho", "diecinueve", "veinte", "veintiuno", "veintidós",
    "veintitrés", "veinticuatro", "veinticinco", "veintiséis", "veintisiete", "veintiocho", "veintinueve"];
const ES_TENS: [&str; 10] = ["", "", "", "treinta", "cuarenta", "cincuenta", "sesenta", "setenta", "ochenta", "noventa"];
const ES_HUNDREDS: [&str; 10] = ["", "ciento", "doscientos", "trescientos", "cuatrocientos", "quinientos", "seiscientos",
    "setecientos", "ochocientos", "novecientos"];

/// 0 to 999 in Spanish; `apocope` shortens a final "uno" before a noun (un millón, veintiún mil).
fn es_lt1000(n: u64, apocope: bool) -> String {
    if n == 100 { return "cien".into(); }
    let (h, r) = (n / 100, n % 100);
    let mut out = Vec::new();
    if h > 0 { out.push(ES_HUNDREDS[h as usize].to_string()); }
    if r > 0 || h == 0 {
        let s = if r < 30 { ES_ONES[r as usize].to_string() }
                else if r % 10 == 0 { ES_TENS[(r / 10) as usize].to_string() }
                else { format!("{} y {}", ES_TENS[(r / 10) as usize], ES_ONES[(r % 10) as usize]) };
        out.push(s);
    }
    let s = out.join(" ");
    if !apocope { return s; }
    if s == "uno" { "un".into() } else if let Some(p) = s.strip_suffix("veintiuno") { format!("{p}veintiún") }
    else if let Some(p) = s.strip_suffix(" y uno") { format!("{p} y un") } else { s }
}

/// Below a million, as a count of something (apocope for the final "uno").
fn es_lt_million(n: u64, apocope: bool) -> String {
    let (k, r) = (n / 1000, n % 1000);
    let mut out = Vec::new();
    if k == 1 { out.push("mil".to_string()); } else if k > 1 { out.push(format!("{} mil", es_lt1000(k, true))); }
    if r > 0 || k == 0 { out.push(es_lt1000(r, apocope)); }
    out.join(" ")
}

/// Below a billón (10^12): millions and the rest.
fn es_lt_billion(n: u64, apocope: bool) -> String {
    let (m, r) = (n / 1_000_000, n % 1_000_000);
    let mut out = Vec::new();
    if m == 1 { out.push("un millón".to_string()); } else if m > 1 { out.push(format!("{} millones", es_lt_million(m, true))); }
    if r > 0 || m == 0 { out.push(es_lt_million(r, apocope)); }
    out.join(" ")
}

/// A whole number in Spanish words (long scale: millón, mil millones, billón, trillón).
pub fn es_number(n: u64) -> String {
    let (t, r) = (n / 1_000_000_000_000_000_000, n % 1_000_000_000_000_000_000);
    let (b, r) = (r / 1_000_000_000_000, r % 1_000_000_000_000);
    let mut out = Vec::new();
    if t == 1 { out.push("un trillón".to_string()); } else if t > 1 { out.push(format!("{} trillones", es_lt_billion(t, true))); }
    if b == 1 { out.push("un billón".to_string()); } else if b > 1 { out.push(format!("{} billones", es_lt_billion(b, true))); }
    if r > 0 || (t == 0 && b == 0) { out.push(es_lt_billion(r, false)); }
    out.join(" ")
}

fn number(lang: Lang, n: u64) -> String { if lang == Lang::En { en_number(n) } else { es_number(n) } }

/// Lamports as SOL, exactly: the whole part in words, then each digit after the point, trailing zeros dropped.
pub fn sol(lang: Lang, lamports: u64) -> String {
    let (whole, frac) = (lamports / 1_000_000_000, lamports % 1_000_000_000);
    let mut s = number(lang, whole);
    if frac > 0 {
        let digits = format!("{frac:09}");
        let digits = digits.trim_end_matches('0');
        s.push_str(if lang == Lang::En { " point" } else { " coma" });
        for d in digits.bytes() { s.push(' '); s.push_str(&number(lang, (d - b'0') as u64)); }
    }
    s.push_str(" SOL");
    s
}

fn signed(lang: Lang, x: i64, unit: impl Fn(u64) -> String) -> String {
    let (neg, pos) = if lang == Lang::En { ("minus", "plus") } else { ("menos", "más") };
    if x < 0 { format!("{neg} {}", unit(x.unsigned_abs())) } else if x > 0 { format!("{pos} {}", unit(x as u64)) } else { unit(0) }
}

// ---------------------------------------------------------------- rendering

struct R<'a> { lang: Lang, contacts: Contacts<'a>, vault: [u8; 32] }

impl R<'_> {
    fn t<'s>(&self, en: &'s str, es: &'s str) -> &'s str { if self.lang == Lang::En { en } else { es } }

    fn who(&self, a: &[u8; 32]) -> String {
        let w = check_words(self.lang, a);
        if *a == self.vault { return format!("{} ({} {w})", self.t("your own account", "tu propia cuenta"), self.t("check words", "palabras de control")); }
        match self.contacts.name(a) {
            Some(n) => format!("{n} ({} {w})", self.t("check words", "palabras de control")),
            None => format!("{} ({} {w})", self.t("an address that is not in your contacts", "una dirección que no está en tus contactos"),
                            self.t("check words", "palabras de control")),
        }
    }
    fn code(&self, what: (&str, &str), bytes: &[u8]) -> String { format!("{} {}", self.t(what.0, what.1), check_words(self.lang, bytes)) }
    fn n(&self, x: u64) -> String { number(self.lang, x) }
    fn sol(&self, x: u64) -> String { sol(self.lang, x) }
    fn blocks(&self, x: u64) -> String { format!("{} {}", self.n(x), if x == 1 { self.t("block", "bloque") } else { self.t("blocks", "bloques") }) }

    fn expect(&self, e: &Expect) -> String {
        let unit = |x: u64| if e.what == EXPECT_LAMPORTS { self.sol(x) } else { format!("{} {}", self.n(x), self.t("token units", "unidades del token")) };
        let who = if e.what == EXPECT_LAMPORTS { self.who(&e.account) }
                  else { format!("{} {}", self.t("the token account", "la cuenta de tokens"), self.who(&e.account)) };
        format!("{who} {} {} {} {}", self.t("changes by between", "cambia entre"), signed(self.lang, e.min, unit),
                self.t("and", "y"), signed(self.lang, e.max, unit))
    }

    fn kind(&self, k: &Kind) -> String {
        match k {
            Kind::Transfer { to, lamports } => format!("{} {} {} {}.", self.t("Send", "Enviar"), self.sol(*lamports), self.t("to", "a"), self.who(to)),
            Kind::Tip { lamports } => format!("{} {}.", self.t("Pay the sender a tip of", "Pagar al remitente una propina de"), self.sol(*lamports)),
            Kind::Invoke { program, metas, data } => {
                let signs = metas.iter().any(|m| m.is_signer);
                let mut enc = Vec::new();
                enc.extend_from_slice(program);
                for m in metas { enc.extend_from_slice(&m.pubkey); enc.push(m.is_signer as u8); enc.push(m.is_writable as u8); }
                enc.extend_from_slice(data);
                format!("{} {} {} {} {}{}. {}.", self.t("Use the app", "Usar la aplicación"), self.who(program), self.t("with", "con"),
                        self.n(metas.len() as u64), if metas.len() == 1 { self.t("account", "cuenta") } else { self.t("accounts", "cuentas") },
                        if signs { self.t(", acting as your account", ", actuando como tu cuenta") } else { "" },
                        self.code(("Details code", "Código de detalles"), &enc))
            }
            Kind::Rotate { main_root, rec_root } => format!("{} {}.", self.t("Replace all your keys with new ones.", "Cambiar todas tus claves por otras nuevas."),
                self.code(("New keys code", "Código de claves nuevas"), &[&main_root[..], &rec_root[..]].concat())),
            Kind::Noop => self.t("Do nothing; this keeps your account active.", "No hacer nada; esto mantiene tu cuenta activa.").into(),
            Kind::Batch(items) => {
                let mut s = format!("{} {} {}:", self.t("Do these", "Hacer estas"), self.n(items.len() as u64), self.t("things in order", "cosas en orden"));
                for (q, it) in items.iter().enumerate() { s.push_str(&format!(" {}. {}", self.n(q as u64 + 1), self.kind(it))); }
                s
            }
            Kind::SessionGrant { key, expires_slot, cap } => self.session(*cap, *expires_slot, ("a key on this device", "una clave de este dispositivo"), key),
            Kind::SessionGrantFalcon { pk_hash, expires_slot, cap } => self.session(*cap, *expires_slot, ("a Falcon key", "una clave Falcon"), pk_hash),
            Kind::SessionGrantWots { root, expires_slot, cap } => self.session(*cap, *expires_slot, ("one-time hash keys", "claves hash de un solo uso"), root),
            Kind::SessionRevoke => self.t("Stop quick payments.", "Detener los pagos rápidos.").into(),
            Kind::Veto => self.t("Stop the payment that is waiting, and any claim by your heir.", "Detener el pago en espera y cualquier reclamo de tu heredero.").into(),
            Kind::Solo(inner) => format!("{} {}", self.kind(inner), self.t("This must be the only thing in its transaction.", "Debe ser lo único en su transacción.")),
            Kind::Bound { expect, inner } => {
                let conds: Vec<String> = expect.iter().map(|e| self.expect(e)).collect();
                format!("{} {} {}.", self.kind(inner), self.t("Only if", "Solo si"), conds.join(if self.lang == Lang::En { ", and " } else { ", y " }))
            }
            Kind::SetPolicy { off: true, .. } => self.t("Turn off your spending limit.", "Desactivar tu límite de gasto.").into(),
            Kind::SetPolicy { cap, window, hold, d0, allow, .. } => {
                let mut s = format!("{} {} {} {}, {} {}.", self.t("Set your spending limit to", "Fijar tu límite de gasto en"), self.sol(*cap),
                    self.t("every", "cada"), self.blocks(*window), self.t("and hold anything beyond it for", "y retener todo lo que lo supere durante"), self.blocks(*hold));
                if !allow.is_empty() {
                    let names: Vec<String> = allow.iter().map(|a| self.who(a)).collect();
                    s.push_str(&format!(" {} {}.", self.t("Send only to", "Enviar solo a"), names.join("; ")));
                }
                if *d0 > 0 { s.push_str(&format!(" {} {}.", self.t("Each try to use your key costs at least", "Cada intento de usar tu clave cuesta al menos"), self.sol(*d0))); }
                s
            }
            Kind::SetGuardians { tips, deposit } => {
                let n = tips.iter().filter(|t| **t != [0u8; 48]).count() as u64;
                if n == 0 { return self.t("Remove your guardians.", "Quitar a tus guardianes.").into(); }
                format!("{} {} {} {}. {}.", self.t("Name", "Nombrar"), self.n(n),
                    self.t("guardians who can only stop a payment, each paying your account", "guardianes que solo pueden detener un pago, y cada uno paga a tu cuenta"),
                    self.sol(*deposit), self.code(("Guardians code", "Código de guardianes"), &[&tips[0][..], &tips[1][..]].concat()))
            }
            Kind::SetDuress { tip } => if *tip == [0u8; 48] { self.t("Remove your emergency code.", "Quitar tu código de emergencia.").into() }
                else { format!("{} {}.", self.t("Set an emergency code.", "Fijar un código de emergencia."), self.code(("Code", "Código"), tip)) },
            Kind::SetHeir { to, tip, wait } => if *tip == [0u8; 48] { self.t("Remove your heir.", "Quitar a tu heredero.").into() }
                else { format!("{} {} {}, {} {} {}. {}.", self.t("Name", "Nombrar a"), self.who(to), self.t("as your heir", "como tu heredero"),
                    self.t("paid after", "que cobra después de"), self.blocks(*wait), self.t("with no word from you", "sin noticias tuyas"),
                    self.code(("Heir code", "Código del heredero"), tip)) },
            Kind::AddDevice { d, root } => format!("{} {} {}. {}.", self.t("Add device", "Añadir el dispositivo"), self.n(*d as u64 + 1),
                self.t("with its own key", "con su propia clave"), self.code(("Device code", "Código del dispositivo"), root)),
            Kind::RevokeDevice { d } => format!("{} {}.", self.t("Remove device", "Quitar el dispositivo"), self.n(*d as u64 + 1)),
        }
    }

    fn session(&self, cap: u64, until: u64, how: (&str, &str), key: &[u8]) -> String {
        format!("{} {} {} {} {} {}. {}.", self.t("Allow quick payments of up to", "Permitir pagos rápidos de hasta"), self.sol(cap),
                self.t("until block", "hasta el bloque"), self.n(until), self.t("with", "con"), self.t(how.0, how.1),
                self.code(("Key code", "Código de clave"), key))
    }
}

/// Render a kind alone.
pub fn render_kind(kind: &Kind, vault: &[u8; 32], contacts: Contacts, lang: Lang) -> String {
    R { lang, contacts, vault: *vault }.kind(kind)
}

/// Render a whole action: who acts, what it does, and an action code over the exact bytes.
pub fn render(action: &Action, vault: &[u8; 32], contacts: Contacts, lang: Lang) -> String {
    let r = R { lang, contacts, vault: *vault };
    let from = match action.track {
        frccr_core::TRACK_MAIN => r.t("From your main key:", "Desde tu clave principal:").to_string(),
        frccr_core::TRACK_RECOVERY => r.t("From your recovery key:", "Desde tu clave de recuperación:").to_string(),
        t => format!("{} {}:", r.t("From device", "Desde el dispositivo"), r.n(guard::device_of(t).map_or(0, |d| d as u64 + 1))),
    };
    format!("{from} {} {}.", r.kind(&action.kind), r.code(("Action code", "Código de la acción"), &action.encode()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use frccr_core::{Meta, N};
    use std::collections::HashSet;

    #[test]
    fn numbers() {
        assert_eq!(en_number(0), "zero");
        assert_eq!(en_number(21), "twenty-one");
        assert_eq!(en_number(100), "one hundred");
        assert_eq!(en_number(1_000_001), "one million one");
        assert_eq!(en_number(1_234_567), "one million two hundred thirty-four thousand five hundred sixty-seven");
        assert_eq!(es_number(1), "uno");
        assert_eq!(es_number(21), "veintiuno");
        assert_eq!(es_number(100), "cien");
        assert_eq!(es_number(101), "ciento uno");
        assert_eq!(es_number(1000), "mil");
        assert_eq!(es_number(21_000), "veintiún mil");
        assert_eq!(es_number(31_000), "treinta y un mil");
        assert_eq!(es_number(1_000_000), "un millón");
        assert_eq!(es_number(2_500_000), "dos millones quinientos mil");
        assert_eq!(es_number(1_000_000_000), "mil millones");
        assert_eq!(es_number(1_000_000_000_000), "un billón");
        assert!(es_number(u64::MAX).starts_with("dieciocho trillones"));
        assert_eq!(sol(Lang::En, 1_500_000_000), "one point five SOL");
        assert_eq!(sol(Lang::En, 1), "zero point zero zero zero zero zero zero zero zero one SOL");
        assert_eq!(sol(Lang::Es, 2_000_000_000), "dos SOL");
    }

    #[test]
    fn numbers_are_injective() {
        for lang in [Lang::En, Lang::Es] {
            let big: HashSet<String> = (0..2000).map(|k| number(lang, u64::MAX - k)).chain((0..64).map(|k| number(lang, 1u64 << k))).collect();
            assert_eq!(big.len(), 2064, "{lang:?}");
            let words: HashSet<String> = (0..200_000u64).map(|n| number(lang, n)).collect();
            assert_eq!(words.len(), 200_000, "{lang:?}");
            let lam: HashSet<String> = (0..100_000u64).map(|n| sol(lang, n * 7_919)).collect();
            assert_eq!(lam.len(), 100_000);
        }
    }

    /// A small deterministic generator, so the test needs no dependency and reruns the same cases.
    struct Gen(u64);
    impl Gen {
        fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
        fn below(&mut self, n: u64) -> u64 { self.next() % n }
        fn a32(&mut self) -> [u8; 32] { let mut a = [0u8; 32]; for b in a.iter_mut() { *b = self.next() as u8; } a }
        fn a48(&mut self) -> [u8; N] { let mut a = [0u8; N]; for b in a.iter_mut() { *b = self.next() as u8; } a }
        fn amount(&mut self) -> u64 { match self.below(3) { 0 => self.below(10_000), 1 => self.below(10_000_000_000), _ => self.next() } }
        fn simple(&mut self, book: &[[u8; 32]]) -> Kind {
            let to = if self.below(2) == 0 { book[self.below(book.len() as u64) as usize] } else { self.a32() };
            match self.below(13) {
                0 | 1 | 2 => Kind::Transfer { to, lamports: self.amount() },
                3 => Kind::Tip { lamports: self.amount() },
                4 => Kind::Invoke { program: self.a32(), metas: (0..self.below(3)).map(|_| Meta { pubkey: self.a32(), is_signer: self.below(2) == 0, is_writable: true }).collect(),
                                    data: (0..self.below(8)).map(|_| self.next() as u8).collect() },
                5 => Kind::SessionGrant { key: self.a32(), expires_slot: self.amount(), cap: self.amount() },
                6 => Kind::SessionGrantWots { root: self.a32(), expires_slot: self.amount(), cap: self.amount() },
                7 => Kind::SetPolicy { cap: self.amount(), window: 1 + self.below(1000), hold: 1 + self.below(1000), d0: self.below(3) * 1000,
                                       allow: (0..self.below(3)).map(|_| self.a32()).collect(), off: false },
                8 => Kind::SetHeir { to, tip: self.a48(), wait: self.amount() },
                9 => Kind::AddDevice { d: self.below(4) as u8, root: self.a48() },
                10 => Kind::RevokeDevice { d: self.below(4) as u8 },
                11 => Kind::SetGuardians { tips: [self.a48(), self.a48()], deposit: self.amount() },
                _ => Kind::Rotate { main_root: self.a48(), rec_root: self.a48() },
            }
        }
        fn kind(&mut self, book: &[[u8; 32]], vault: &[u8; 32]) -> Kind {
            match self.below(6) {
                0 => Kind::Batch((0..2 + self.below(3)).map(|_| self.simple(book)).collect()),
                1 => { let a = self.amount() as i64; Kind::Bound { expect: vec![Expect { account: *vault, what: 0, min: -(a.abs() % 1_000_000_000), max: 0 }], inner: Box::new(self.simple(book)) } }
                2 => Kind::Solo(Box::new(self.simple(book))),
                _ => self.simple(book),
            }
        }
    }

    #[test]
    fn readback_is_injective_on_100k_actions() {
        let mut g = Gen(0x5eed_f00d_cafe_d00d);
        let book: Vec<[u8; 32]> = (0..5).map(|_| g.a32()).collect();
        let names = ["Ada", "Bayo", "Chidi", "Dami", "Efe"];
        let entries: Vec<([u8; 32], &str)> = book.iter().zip(names).map(|(a, n)| (*a, n)).collect();
        let vault = g.a32();
        for lang in [Lang::En, Lang::Es] {
            let mut by_text = std::collections::HashMap::new();
            for _ in 0..100_000 {
                let k = g.kind(&book, &vault);
                let enc = { let mut b = Vec::new(); frccr_core::encode_kind(&k, &mut b); b };
                let text = render_kind(&k, &vault, Contacts(&entries), lang);
                assert!(!text.contains("0x") && !text.chars().any(|c| c.is_ascii_digit()), "no digits or hex: {text}");
                if let Some(prev) = by_text.insert(text.clone(), enc.clone()) { assert_eq!(prev, enc, "two different kinds read the same: {text}"); }
            }
        }
    }

    #[test]
    fn contacts_and_strangers_read_differently() {
        let (a, b, vault) = ([1u8; 32], [2u8; 32], [9u8; 32]);
        let c = [(a, "Ada")];
        let t1 = render_kind(&Kind::Transfer { to: a, lamports: 2_500_000_000 }, &vault, Contacts(&c), Lang::En);
        let t2 = render_kind(&Kind::Transfer { to: b, lamports: 2_500_000_000 }, &vault, Contacts(&c), Lang::En);
        assert!(t1.starts_with("Send two point five SOL to Ada (check words "), "{t1}");
        assert!(t2.contains("not in your contacts"), "{t2}");
        let es = render_kind(&Kind::Transfer { to: a, lamports: 2_500_000_000 }, &vault, Contacts(&c), Lang::Es);
        assert!(es.starts_with("Enviar dos coma cinco SOL a Ada (palabras de control "), "{es}");
    }
}
