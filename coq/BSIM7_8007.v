(* BSIM7_8007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54354225561612 ops=22757232 p=12 *)
Lemma bsim_8007_00 : halts (TM_from_str "1RB0LC_0LA0RF_1LD---_1LE1RD_1RB1LG_0RE1RF_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22757248). vm_cast_no_check (eq_refl (Some true)). Qed.
