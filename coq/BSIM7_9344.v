(* BSIM7_9344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=316814391350732 ops=41939435 p=12 *)
Lemma bsim_9344_00 : halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_1RE0RC_1RA0LF_1LB1RF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41939451). vm_cast_no_check (eq_refl (Some true)). Qed.
