(* BSIM7_13108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139977891413663 ops=40330889 p=12 *)
Lemma bsim_13108_00 : halts (TM_from_str "1RB1RF_0RC0RB_1LD1RA_0LE0LD_1RB1LD_1RE1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40330905). vm_cast_no_check (eq_refl (Some true)). Qed.
