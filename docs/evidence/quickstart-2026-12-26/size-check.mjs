import * as K from '@solana/kit';
const kp = await K.generateKeyPairSigner();
for (const n of [0, 300, 1100]) {
  const ix = { programAddress: K.address('11111111111111111111111111111111'), accounts: [], data: new Uint8Array(n) };
  for (const v of [0, 1]) {
    let m = K.pipe(K.createTransactionMessage({ version: v }), (m) => K.setTransactionMessageFeePayerSigner(kp, m),
      (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 1n }, m),
      (m) => K.appendTransactionMessageInstructions([ix], m));
    if (v) m = K.setTransactionMessageConfig({ computeUnitLimit: 200000 }, m);
    const unsigned = K.getTransactionEncoder().getSizeFromValue(K.compileTransaction(m));
    const signed = Buffer.from(K.getBase64EncodedWireTransaction(await K.signTransactionMessageWithSigners(m)), 'base64').length;
    console.log(`data ${n} v${v}: unsigned ${unsigned}, signed ${signed}`, unsigned === signed ? 'same' : 'DIFFERENT');
  }
}
