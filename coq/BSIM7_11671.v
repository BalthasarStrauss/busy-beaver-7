(* BSIM7_11671.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302569970078 ops=47550236 p=12 *)
Lemma bsim_11671_00 : halts (TM_from_str "1RB0LB_0LC1LB_1RD1LA_0RE0RD_1LF1RD_0LG---_1LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47550252). vm_cast_no_check (eq_refl (Some true)). Qed.
