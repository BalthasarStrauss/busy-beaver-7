(* BSIM7_12298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65494717887033 ops=25928096 p=12 *)
Lemma bsim_12298_00 : halts (TM_from_str "1RB1RG_1LC---_1RD1RC_1LE1RA_1LF0RE_1LG0LF_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25928112). vm_cast_no_check (eq_refl (Some true)). Qed.
