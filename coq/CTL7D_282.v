(* CTL7D_282.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 282) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_1LE0RF_1RB1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_1RE0LF_1LB1LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0RB_1LA1RF_0RD0RC_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0LB_1RA1LF_0LD0LC_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1LD_1LE1RF_1LA0RA_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1RD_1RE1LF_1RA0LA_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RB_1LA1LD_0RC1RF_0RG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LB_1RA1RD_0LC1LF_0LG1LB_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD---_1LE0RF_1LG1LA_1LD1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_0RD---_1RE0LF_1RG1RA_1RD1LG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD---_1LE0LA_1LA0RB_1RG1RD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD---_1RE0RA_1RA0LB_1LG1LD_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_06 : ~halts (TM_from_str "1RB0LD_0RC1RF_0RD---_1LE0LA_1LA0RG_1RG1RD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_0LD---_1RE0RA_1RA0LG_1LG1LD_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_282_07 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC0RA_1LE1LG_0LA0LE_1LB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC0LA_1RE1RG_0RA0RE_1RB1LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RA_1LE0RF_1LC1LA_1LG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD0LA_1RE0LF_1RC1RA_1RG1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_09 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD---_1LE0RC_0LG0LF_1LA0LB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_0RD---_1RE0LC_0RG0RF_1RA0RB_0LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_10 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD---_1LE1LE_0LG0LF_1LA0LB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_0RD---_1RE1RE_0RG0RF_1RA0RB_0LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_0RD---_1LE0RG_1LF1LA_1RD0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_0LD---_1RE0LG_1RF1RA_1LD0LA_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_12 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD---_1LE0LE_1LA0RF_1LF1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD---_1RE0RE_1RA0LF_1RF1RD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_282_13 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD---_1LE0LF_1LA0RD_0LB0RB_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD---_1RE0RF_1RA0LD_0RB0LB_0LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_14 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0RA_1LA1LF_0LA1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0LA_1RA1RF_0RA1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_282_15 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD---_1LE0RD_0LF1RA_1LA0LG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD---_1RE0LD_0RF1LA_1RA0RG_1LE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_16 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0RD_1LE1LE_0LF0LE_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0LD_1RE1RE_0RF0RE_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_17 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1RB_1RE1LF_1LD---_0LA0LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1LB_1LE1RF_1RD---_0RA0RF_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_18 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD0LA_0LE0RF_1RF0LG_0RB1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1RD0RA_0RE0LF_1LF0RG_0LB1LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_19 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD0LA_1RE0RF_---1RF_0RB0RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1RD0RA_1LE0LF_---1LF_0LB0LG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_20 : ~halts (TM_from_str "1RB0LD_1LB0RC_---1RD_1LE0RF_0LA0LD_1RG0LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_---1LD_1RE0LF_0RA0RD_1LG0RA_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_21 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RF1RD_1LE0RC_0LA0LD_1LB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LF1LD_1RE0LC_0RA0RD_1RB0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_22 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RG1RD_1LE0RC_0LA0LF_1LE---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LG1LD_1RE0LC_0RA0RF_1RE---_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_23 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RG1RD_1LE1LF_0LA0LD_---1RB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LG1LD_1RE1RF_0RA0RD_---1LB_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_282_24 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF1LA_1LE0LA_0RB1LA_1RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1LC_0LF1RA_1RE0RA_0LB1RA_1LG1LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
