(* BSIM7_5813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082546882199 ops=30827360 p=12 *)
Lemma bsim_5813_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD0RD_1RA1LB_0LF0RD_0LG0LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827376). vm_cast_no_check (eq_refl (Some true)). Qed.
