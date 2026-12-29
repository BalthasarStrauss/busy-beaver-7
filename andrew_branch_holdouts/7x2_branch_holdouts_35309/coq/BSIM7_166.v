(* BSIM7_166.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14131104092 ops=479010 p=10 *)
Lemma bsim_166_00 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB0RE_0RE0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14131104094 ops=479010 p=10 *)
Lemma bsim_166_01 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB0RE_0RE0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14131104093 ops=479010 p=10 *)
Lemma bsim_166_02 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB0RE_0RE1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.
