(* BSIM7_9579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13915514885321 ops=21363912 p=12 *)
Lemma bsim_9579_00 : halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB0LG_0LD0RF_0RE1RF_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21363928). vm_cast_no_check (eq_refl (Some true)). Qed.
