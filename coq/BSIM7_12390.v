(* BSIM7_12390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697074632211 ops=38055400 p=12 *)
Lemma bsim_12390_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LE1LD_0LC---_1LF0RC_0LG1LC_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38055416). vm_cast_no_check (eq_refl (Some true)). Qed.
