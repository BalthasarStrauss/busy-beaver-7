(* BSIM7_218.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527501619 ops=807212 p=12 *)
Lemma bsim_218_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE1RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501623 ops=807212 p=12 *)
Lemma bsim_218_01 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE0LG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501621 ops=807212 p=12 *)
Lemma bsim_218_02 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE0LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.
