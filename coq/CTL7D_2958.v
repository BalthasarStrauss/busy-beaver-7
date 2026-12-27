(* CTL7D_2958.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2958) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG0LD_1LE0LF_1LF1LE_0RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG0RD_1RE0RF_1RF1RE_0LB1RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_01 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LA1RC_1RE1LD_0LA0RC_---1LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_1RA1LC_1LE1RD_0RA0LC_---1RG_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_1LE0RD_1LB0LF_0LA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_1RE0LD_1RB0RF_0RA1RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_03 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RA_1LE1LE_1RF1LA_---0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LA_1RE1RE_1LF1RA_---0LG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_04 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_1LF1LE_1RF1LA_---1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_1RF1RE_1LF1RA_---1LG_1RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2958_05 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RF_0LD1LB_1RD1RG_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LF_0RD1RB_1LD1LG_1LA0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_1RB0LE_1RC0LC_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LF_1LB0RE_1LC0RC_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_0LF1LD_---0RG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_0RF1RD_---0LG_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2958_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_0LC0LB_0RA---_0RD1RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_0RC0RB_0LA---_0LD1LG_1RG0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2958_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LC0LB_0RA---_1RG0LB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RC0RB_0LA---_1LG0RB_1RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LF_1LF1RE_0RA0RD_1RD1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RF_1RF1LE_0LA0LD_1LD1RC_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RA_1RB0LE_0LC0LF_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LA_1LB0RE_0RC0RF_1RA0RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RA0LA_0RF0RF_0LD0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LA0RA_0LF0LF_0RD0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_0LF0LE_1LC1LD_1RA---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LG_0RF0RE_1RC1RD_1LA---_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_1RF1RG_1LB0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_1LF1LG_1RB0RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1LB1RC_1RE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1RB1LC_1LE1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_16 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB0LB_1RE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB0RB_1LE1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2958_17 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD0LF_1RE0LA_1LD0RG_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1LD0RF_1LE0RA_1RD0LG_1LA0LA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LB_1LC0LD_0RB0RF_1RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RB_1RC0RD_0LB0LF_1LC0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1RA1LC_1RF0RA_1LE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LG_1LA1RC_1LF0LA_1RE1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_20 : ~halts (TM_from_str "1RB0LE_0LB0LC_1LD---_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0RC_1RD---_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_21 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RF_1RE1RB_1LA1LE_0RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD1LF_1LE1LB_1RA1RE_0LG1LB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_22 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1LD_0LE1LD_1RC0LG_1LE1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_0LF1RD_0RE1RD_1LC0RG_1RE1LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_23 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_0RF1LA_1RD0LD_1LG1RD_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_0LF1RA_1LD0RD_1RG1LD_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2958_24 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LB0RC_1RB1LF_1LG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RB0LC_1LB1RF_1RG0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
