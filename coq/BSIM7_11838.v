(* BSIM7_11838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145556587442 ops=29194090 p=12 *)
Lemma bsim_11838_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LF0RD_---0LE_1LB1LG_1LA0LE_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some true)). Qed.
