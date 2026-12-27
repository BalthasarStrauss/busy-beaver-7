(* BSIM7_2905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70956778696736 ops=36539485 p=10 *)
Lemma bsim_2905_00 : halts (TM_from_str "1RB0LE_1LC1RF_0RE1LD_0LC1RA_1RD1LA_0RG---_1RC0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36539501). vm_cast_no_check (eq_refl (Some true)). Qed.
