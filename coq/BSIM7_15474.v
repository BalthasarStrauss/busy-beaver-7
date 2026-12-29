(* BSIM7_15474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39439556572 ops=22147701 p=12 *)
Lemma bsim_15474_00 : halts (TM_from_str "1RB1RF_0RC0LD_1LD0RG_1LE1LC_1RA0LC_---1RA_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22147717). vm_cast_no_check (eq_refl (Some true)). Qed.
