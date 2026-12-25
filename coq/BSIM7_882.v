(* BSIM7_882.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35243251776079 ops=29358455 p=12 *)
Lemma bsim_882_00 : halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LD_0LA0RA_0RE1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29358471). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92153940020 ops=29372834 p=8 *)
Lemma bsim_882_01 : halts (TM_from_str "1RB1LD_1LC1RG_1LD1LB_1RE0RF_1LF0RD_0RA0LB_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29372850). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66703466375442 ops=29422118 p=12 *)
Lemma bsim_882_02 : halts (TM_from_str "1RB0RC_1LA1RB_0RE1RD_1LE1RA_1LA1RF_---1LG_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422134). vm_cast_no_check (eq_refl (Some true)). Qed.
