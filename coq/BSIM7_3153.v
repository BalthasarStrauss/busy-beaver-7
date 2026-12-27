(* BSIM7_3153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94814490240064 ops=37840463 p=10 *)
Lemma bsim_3153_00 : halts (TM_from_str "1RB---_1LC0LD_0LD1LB_1RE1LG_1RF0LB_1LC0RF_0LA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37840479). vm_cast_no_check (eq_refl (Some true)). Qed.
