(* CTL7D_5807.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5807) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_00 : ~halts (TM_from_str "1RB0LB_1LB0RC_1RA1RD_1LE0LF_1RC1LD_0LG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB0LC_1LA1LD_1RE0RF_1LC1RD_0RG1RC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_01 : ~halts (TM_from_str "1RB0LB_1LC0RB_1LF0LD_1RD0RE_1RA---_0LC1LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_1RF0RD_1LD0LE_1LA---_0RC1RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LC_1RE0LA_1RE0RF_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD0RC_1LE0RA_1LE0LF_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0RC_1RB0LF_0RB0LC_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0LC_1LB0RF_0LB0RC_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_04 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD1RA_1LE0RF_1LC0LE_0RC---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD1LA_1RE0LF_1RC0RE_0LC---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_05 : ~halts (TM_from_str "1RB0LC_0LB1LC_0RD1LB_1LF1RE_1RD0RG_0LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RC_0LD1RB_1RF1LE_1LD0LG_0RA1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_06 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RD0LD_0RE1LB_1LC1RF_1RE0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RG_0LD0RD_0LE1RB_1RC1LF_1LE0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5807_07 : ~halts (TM_from_str "1RB0LC_0LC1LC_---0RD_1LE0RF_1LA0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_---0LD_1RE0LF_1RA0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_08 : ~halts (TM_from_str "1RB0LC_0LC1RA_---1LD_0RB0LE_1LA1LF_0LG1LF_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_---1RD_0LB0RE_1RA1RF_0RG1RF_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_09 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_1LE1LG_0LF---_1RC0RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0LA1RD_1RE1RG_0RF---_1LC0LC_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_10 : ~halts (TM_from_str "1RB0LC_0RC0LA_1LD1RE_1RC0LF_1LF0RC_0LG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RA_1RD1LE_1LC0RF_1RF0LC_0RG1RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LG_1LE0LF_0RB0LF_1LA1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RG_1RE0RF_0LB0RF_1RA1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LG_1LE0LF_0RB1RF_1LA1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RG_1RE0RF_0LB1LF_1RA1RD_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RB0LF_1LA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RG_0LB0RF_1RA---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE1LG_0RB0LF_1LA---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE1RG_0LB0RF_1RA---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_15 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE1LG_1LF1LA_0RB0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RE_1RE1RG_1RF1RA_0LB0LG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5807_16 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_0LE0LD_0RB1LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RE_0RE0RD_0LB1RD_0LA1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_17 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_18 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0LB_0RE---_1RF0RE_1LC1RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0RB_0LE---_1LF0LE_1RC1LG_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5807_19 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE0RD_0RG0RF_1LC---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RA_0LE0LD_0LG0LF_1RC---_0RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_20 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_1LE1LF_0RD---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0LA1RD_1RE1RF_0LD---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5807_21 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LF0LD_0RE1LA_1RF1RG_1RB1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_0RF0RD_0LE1RA_1LF1LG_1LB1LE_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RG1LD_1LA1LE_1RB0LF_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LG1RD_1RA1RE_1LB0RF_1LA0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_23 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LF_0RF1RB_0RD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE0RF_0LF1LB_0LD1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5807_24 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RC1LD_0LE1LA_1RE1LF_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LC1RD_0RE1RA_1LE1RF_0LG0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
