(* BSIM7_630.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28395629356 ops=20592557 p=12 *)
Lemma bsim_630_00 : halts (TM_from_str "1RB0LF_1RC0RC_0RD0RG_1LE0LE_1LA0LC_---0LG_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20592573). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64630448200364 ops=20629747 p=12 *)
Lemma bsim_630_01 : halts (TM_from_str "1RB1LD_0RC0RF_1RD0LD_1RE0LD_1LA0RA_1RG0RC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20629763). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107429984138 ops=20714163 p=12 *)
Lemma bsim_630_02 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LF_1LE1RA_0RA1LC_1LC1RB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20714179). vm_cast_no_check (eq_refl (Some true)). Qed.
