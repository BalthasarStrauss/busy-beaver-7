(* BSIM7_14080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56928734698 ops=23548886 p=12 *)
Lemma bsim_14080_00 : halts (TM_from_str "1RB1RF_1RC1RE_1LD0RB_0LA1LD_---1RA_1LB0LG_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23548902). vm_cast_no_check (eq_refl (Some true)). Qed.
