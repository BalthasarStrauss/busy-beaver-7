(* BSIM7_9102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25967109521221 ops=24802154 p=12 *)
Lemma bsim_9102_00 : halts (TM_from_str "1RB0RB_0RC1RA_0LC1RD_1RE0LF_1LF---_0LG1LF_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24802170). vm_cast_no_check (eq_refl (Some true)). Qed.
