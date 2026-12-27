(* BSIM7_6041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117551138648937 ops=37198208 p=7 *)
Lemma bsim_6041_00 : halts (TM_from_str "1RB1RC_1LC0LB_1RD1LB_0RF0RE_1RG0RA_1RG---_1LC0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
