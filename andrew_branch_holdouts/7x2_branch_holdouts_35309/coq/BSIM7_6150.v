(* BSIM7_6150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4615913590 ops=93852587 p=12 *)
Lemma bsim_6150_00 : ~ halts (TM_from_str "1RB---_0RC1LE_1LD1LB_0LB0RA_1RF0LE_1RG1RE_0RD0RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 93852603). vm_cast_no_check (eq_refl (Some false)). Qed.
