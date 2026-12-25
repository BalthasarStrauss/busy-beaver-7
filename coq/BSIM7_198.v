(* BSIM7_198.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48760198097 ops=23227628 p=12 *)
Lemma bsim_198_00 : halts (TM_from_str "1RB0LC_1LA0RD_1LD1RF_0LE0RG_1RA0LB_0RC1LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86482253083 ops=26695312 p=12 *)
Lemma bsim_198_01 : halts (TM_from_str "1RB1LF_0LC1RA_1LD1LB_0RE1LE_1LG0RA_1RA1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26695328). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68871631777 ops=28066152 p=12 *)
Lemma bsim_198_02 : halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE0RB_1LB1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.
