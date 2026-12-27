(* BSIM7_10105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656195393957 ops=27139717 p=12 *)
Lemma bsim_10105_00 : halts (TM_from_str "1RB0RA_1LC0RC_0LF0LD_0RE0LB_1LF---_0RG1LD_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
