(* BSIM7_2259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47340231122549 ops=31546884 p=8 *)
Lemma bsim_2259_00 : halts (TM_from_str "1RB1LG_0RC1RD_1LC1LD_1RE1RG_---0RF_0RB0LA_1RC1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31546900). vm_cast_no_check (eq_refl (Some true)). Qed.
