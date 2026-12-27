(* BSIM7_4326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54266261805 ops=27247298 p=12 *)
Lemma bsim_4326_00 : halts (TM_from_str "1RB0RD_1LC1LE_1LD1LB_0RE0LC_---1RF_1LG0RA_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247314). vm_cast_no_check (eq_refl (Some true)). Qed.
