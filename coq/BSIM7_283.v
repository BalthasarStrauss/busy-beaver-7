(* BSIM7_283.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19634975727143 ops=32505097 p=12 *)
Lemma bsim_283_00 : halts (TM_from_str "1RB1LD_0RC1RG_1LD0RD_1RE0LF_1RA1RC_0LA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32505113). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=175914697132492 ops=65896991 p=12 *)
Lemma bsim_283_01 : halts (TM_from_str "1RB1LD_0RC0RB_0RD1RF_1LE0LE_0LA1LE_0RG0RB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65897007). vm_cast_no_check (eq_refl (Some true)). Qed.
