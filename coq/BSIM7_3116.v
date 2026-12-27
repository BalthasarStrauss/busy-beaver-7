(* BSIM7_3116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=375602733713845 ops=37449581 p=12 *)
Lemma bsim_3116_00 : halts (TM_from_str "1RB---_0RC1RD_0LD0RF_1LE1RD_1RF0LE_1RG1RA_0LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37449597). vm_cast_no_check (eq_refl (Some true)). Qed.
