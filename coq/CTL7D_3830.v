(* CTL7D_3830.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3830) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_00 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0RF_1LE1RB_1RA0LF_0LE0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0LF_1RE1LB_1LA0RF_0RE0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_01 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RA_0LE---_0LF1LE_1LB1RD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0LA_0RE---_0RF1RE_1RB1LD_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3830_02 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0LC_1RE1LB_1LF1RA_1LD0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0RC_1LE1RB_1RF1LA_1RD0RF_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3830_03 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LC0RD_1RB0LE_1LF1LF_0LD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RC0LD_1LB0RE_1RF1RF_0RD0RF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3830_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_1RE0LC_1RA1LC_0RE1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RE_1LE0RC_1LA1RC_0LE1LF_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_05 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RE_0LE---_1LF0LF_1RA0LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LE_0RE---_1RF0RF_1LA0RE_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_06 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD---_1LE1LD_1LG0LF_0LD0LA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD---_1RE1RD_1RG0RF_0RD0RA_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_07 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_0LE0RC_1LF0LE_1RA0LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1RC_0RE0LC_1RF0RE_1LA0RC_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_08 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_1LD0RA_0RG1LF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_1RD0LA_0LG1RF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RD0RC_1LE1RA_0LF0LE_1RF0RD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD0LC_1RE1LA_0RF0RE_1LF0LD_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_10 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_0RB0LG_1RF0LC_0RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_0LB0RG_1LF0RC_0LA0LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3830_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LA_0RA1RB_0LC1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RA_0LA1LB_0RC1LE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LC_0RA1RF_1RA0RF_1LF0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RC_0LA1LF_1LA0LF_1RF0RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0LC1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0RC1LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_15 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_1LE1LB_1RF0LA_1LG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_1RE1RB_1LF0RA_1RG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_16 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LE0LD_1RC1RA_0LF0LE_1RF1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_1RE0RD_1LC1LA_0RF0RE_1LF1RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_17 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1LD_0LB1LD_1RF1LB_---0RA_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1RD_0RB1RD_1LF1RB_---0LA_0LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_18 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LA1LD_0RB1LF_0RE1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1RA1RD_0LB1RF_0LE1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_19 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LG0LD_1RE0LE_0RB1LA_0RA---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RG0RD_1LE0RE_0LB1RA_0LA---_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_20 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0LD_1RA0LE_0RG1LF_1LD1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_---0RD_1LA0RE_0LG1RF_1RD1RB_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_21 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1LE1LC_1LF1LA_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1RE1RC_1RF1RA_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE0LD_0LC0LE_1RF0LC_1RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE0RD_0RC0RE_1LF0RC_1LA0LE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_23 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RE_1RA0LE_0RF0LD_0LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LE_1LA0RE_0LF0RD_0RC1LA_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3830_24 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0LC_1LE1RD_1LF1LF_1RA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0RC_1RE1LD_1RF1RF_1LA1RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
