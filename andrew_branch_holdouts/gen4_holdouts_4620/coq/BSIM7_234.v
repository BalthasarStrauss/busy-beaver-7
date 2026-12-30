(* BSIM7_234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=17397627098 ops=264738957 p=12 *)
Lemma bsim_234_00 : ~ halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LE0RB_1LF1LG_1RA0LF_---1RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 264738973). vm_cast_no_check (eq_refl (Some false)). Qed.
