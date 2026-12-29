(* BSIM7_12911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77501050539098 ops=39868490 p=10 *)
Lemma bsim_12911_00 : halts (TM_from_str "1RB1LC_1LB1RA_---1RD_0RE0RD_1LE1LF_0RG0LG_1LA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39868506). vm_cast_no_check (eq_refl (Some true)). Qed.
