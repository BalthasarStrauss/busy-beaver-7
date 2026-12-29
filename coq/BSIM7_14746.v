(* BSIM7_14746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56289778937 ops=20136405 p=12 *)
Lemma bsim_14746_00 : halts (TM_from_str "1RB0LE_1RC1LF_1LD0RB_1RE1LD_1LB1LA_1RF1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20136421). vm_cast_no_check (eq_refl (Some true)). Qed.
