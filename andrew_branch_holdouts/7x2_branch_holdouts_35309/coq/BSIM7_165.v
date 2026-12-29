(* BSIM7_165.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14130931959 ops=479010 p=10 *)
Lemma bsim_165_00 : halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1LE1LA_1LF0RE_1RB0LE_1LB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14130931958 ops=479010 p=10 *)
Lemma bsim_165_01 : halts (TM_from_str "1RB0LC_1LC0RG_---0LD_1LE1LA_1LF0RE_1RB0LE_1LB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14131104093 ops=479010 p=10 *)
Lemma bsim_165_02 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB0RE_0RE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.
