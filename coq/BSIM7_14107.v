(* BSIM7_14107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3847190201140 ops=23759988 p=8 *)
Lemma bsim_14107_00 : halts (TM_from_str "1RB1RF_1RC1RF_1LD1RE_---1LE_1LB0RA_0RG0LF_1RC0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23760004). vm_cast_no_check (eq_refl (Some true)). Qed.
