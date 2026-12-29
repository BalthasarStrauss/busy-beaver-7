(* BSIM7_570.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12277137255 ops=1178488 p=12 *)
Lemma bsim_570_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_1LC1LB_1LF1LA_1RG0LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1178504). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12277137255 ops=1178488 p=12 *)
Lemma bsim_570_01 : halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_1LC1LB_1LF1LA_1RG1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1178504). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62655375456 ops=1196422 p=12 *)
Lemma bsim_570_02 : halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1LE0RF_1RB1LF_0LA0LE_1LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1196438). vm_cast_no_check (eq_refl (Some true)). Qed.
