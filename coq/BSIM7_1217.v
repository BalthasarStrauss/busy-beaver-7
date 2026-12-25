(* BSIM7_1217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37047706211843 ops=20290773 p=12 *)
Lemma bsim_1217_00 : halts (TM_from_str "1RB---_0LC0RG_0LD1LC_1LE0LE_0RF0LB_0RB1LA_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20290789). vm_cast_no_check (eq_refl (Some true)). Qed.
