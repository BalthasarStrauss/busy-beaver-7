(* BSIM7_3289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83088980892 ops=35731215 p=4 *)
Lemma bsim_3289_00 : halts (TM_from_str "1RB0RB_1LC0RA_1RE0LD_0LC---_1LF0RG_1LA1LB_0LD1RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35731231). vm_cast_no_check (eq_refl (Some true)). Qed.
