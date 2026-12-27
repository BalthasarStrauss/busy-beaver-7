(* CTL7D_2912.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2912) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_00 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_0LF0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_0RF0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_01 : ~halts (TM_from_str "1RB1RB_1LC1LB_1RE0LD_1LA0LG_1LB0RF_1RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RB_1LE0RD_1RA0RG_1RB0LF_1LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2912_02 : ~halts (TM_from_str "1RB1RB_1RC1RB_1RD0LF_1LE1RG_0RA1RF_1LB1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1LD0RF_1RE1LG_0LA1LF_1RB1RC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_03 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1LF_0RE0LD_1LB1RA_---0LC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD1RF_0LE0RD_1RB1LA_---0RC_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_04 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0LG1LE_0RC0LE_0RA1RC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_0RG1RE_0LC0RE_0LA1LC_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_05 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD---_0RE0RF_1LB1LG_1RE1RA_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD---_0LE0LF_1RB1RG_1LE1LA_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_06 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1LF_1LE1RF_1LB1LA_0RG0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RE_0LD1RF_1RE1LF_1RB1RA_0LG0RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_07 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1LE1RE_1RA0LE_0RA0LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1RE1LE_1LA0RE_0LA0RG_0RE1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_08 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_1RE1RG_0RA1LC_1RE0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_1LD1RB_1LE1LG_0LA1RC_1LE0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_09 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1LD_1RE0LF_1LE0LA_0RD0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1LA1RD_1LE0RF_1RE0RA_0LD0RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_10 : ~halts (TM_from_str "1RB1RC_0LC1LB_0LF1RD_1LE0RA_1RA0LD_1LG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_0RF1LD_1RE0LA_1LA0RD_1RG0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2912_11 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RG_0LE0LG_1RF0RF_0LC---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LG_0RE0RG_1LF0LF_0RC---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2912_12 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RD_0LE0LD_0RF1LF_1RA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD0LD_0RE0RD_0LF1RF_1LA0RF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_13 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD1RG_1RB1LF_0LA---_1RA0LD_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD1LG_1LB1RF_0RA---_1LA0RD_1LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0RD_1RE0LG_0LF1LC_1LC0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA0LD_1LE0RG_0RF1RC_1RC0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_15 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF1LD_---0LE_1RC0LC_1LG0LB_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF1RD_---0RE_1LC0RC_1RG0RB_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LF1LD_1LC0LE_1LD0LC_1RB0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RF1RD_1RC0RE_1RD0RC_1LB0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_17 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_0LC1LF_0RC1RA_1LD1LG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LE0RD_0RC1RF_0LC1LA_1RD1RG_1LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_18 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RE0LD_1LC1LE_1LD1RF_1RG0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_0LE0RD_1RC1RE_1RD1LF_1LG0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RD0LB_1LE0RC_---0LF_1LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LD0RB_1RE0LC_---0RF_1RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_20 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_0RE1LC_1LG1RF_---0RE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RB_0LE1RC_1RG1LF_---0LE_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_21 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RE1LD_1LC0LB_---1RF_0RG0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RC_1LE1RD_1RC0RB_---1LF_0LG0RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_22 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RA1RD_1RF0LE_1LC1LD_---0RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LA1LD_1LF0RE_1RC1RD_---0LC_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2912_23 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RE_0LA1LC_1RF0LC_1RA1RG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LE_0RA1RC_1LF0RC_1LA1LG_0RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2912_24 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_1LB1LD_0RG1RF_0LC1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_1RB1RD_0LG1LF_0RC1RG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
