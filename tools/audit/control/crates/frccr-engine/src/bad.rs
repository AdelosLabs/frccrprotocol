fn a(self_: &Rpc, url: &str) -> String { format!("failed at {}", self_.url) }
fn b(url: &str) -> String { format!("failed at {url}") }
fn c(r: RevealOut) -> String { format!("{:?}", r.secret) }
fn d(x: Option<u8>) -> u8 { x.unwrap() }
fn e(x: Option<u8>) -> u8 { x.expect("should not fail") }
fn f(reveal: Option<RevealOut>) { if let Some(r) = reveal { println!("{:?}", r); } }
fn g() { let _ = json!({"encoding": "base64", "skipPreflight": false}); }
