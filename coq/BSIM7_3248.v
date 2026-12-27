(* BSIM7_3248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082524046557 ops=30827360 p=12 *)
Lemma bsim_3248_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_0LF0RD_0LG0LA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827376). vm_cast_no_check (eq_refl (Some true)). Qed.
