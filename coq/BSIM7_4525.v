(* BSIM7_4525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28322571077412 ops=21305642 p=12 *)
Lemma bsim_4525_00 : halts (TM_from_str "1RB0LA_0RC1RF_1LC1RD_1RE1LA_1LB1RF_1LG0RB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21305658). vm_cast_no_check (eq_refl (Some true)). Qed.
