(* BSIM7_7309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65669031635 ops=31964562 p=12 *)
Lemma bsim_7309_00 : halts (TM_from_str "1RB0RC_0LC1LF_1LD1LB_0RE1LG_---1RA_1LD1RE_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31964578). vm_cast_no_check (eq_refl (Some true)). Qed.
