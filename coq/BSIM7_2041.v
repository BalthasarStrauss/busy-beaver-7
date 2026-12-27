(* BSIM7_2041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160405855920247 ops=29318967 p=10 *)
Lemma bsim_2041_00 : halts (TM_from_str "1RB0RF_1LC1LG_0LD1LB_0RE0LE_1RF---_0RA1RA_0LB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29318983). vm_cast_no_check (eq_refl (Some true)). Qed.
