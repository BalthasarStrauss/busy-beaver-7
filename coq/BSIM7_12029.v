(* BSIM7_12029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109592812442746 ops=31815762 p=12 *)
Lemma bsim_12029_00 : halts (TM_from_str "1RB0LB_0RC0LE_1LD0RC_1RE1LA_---0LF_0RG1RF_1LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31815778). vm_cast_no_check (eq_refl (Some true)). Qed.
