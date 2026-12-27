(* CTL7D_4392.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4392) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_00 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1RA0LC_0LF1RG_1LC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1LA0RC_0RF1LG_1RC1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_01 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD1RE_1RA0LC_0LF1RG_1LC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD1LE_1LA0RC_0RF1LG_1RC1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_02 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD---_1RG0LE_1LF1LE_1LD1LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD---_1LG0RE_1RF1RE_1RD1RA_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_03 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD---_1RG0LE_1LF1LE_1LD1LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD---_1LG0RE_1RF1RE_1RD1RA_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_04 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0RF_1LC0LE_1LF---_0RA0LD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RA0LF_1RC0RE_1RF---_0LA0RD_1LF1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_05 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD---_1RE0LF_1LD0RA_1LG1LF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1LD---_1LE0RF_1RD0LA_1RG1RF_1RD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4392_06 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD---_1RE0LF_1LF0RA_1LG1LF_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1LD---_1LE0RF_1RF0LA_1RG1RF_1RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_07 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1RE_1RA0LC_0LF1RG_1LC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1LE_1LA0RC_0RF1LG_1RC1RF_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_08 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1LB_1RF0LE_1LC1LE_1LE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1RB_1LF0RE_1RC1RE_1RE0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_09 : ~halts (TM_from_str "1RB0RE_0LC0RE_---1RD_1LE1RF_1RA0LD_0LG1RC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LE_---1LD_1RE1LF_1LA0RD_0RG1LC_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_10 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LD1LC_1LE1RF_1RA0LD_0LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RD1RC_1RE1LF_1LA0RD_0RC1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD0RG_0LB1RD_1LF1LE_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD0LG_0RB1LD_1RF1RE_1LG1RD_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_1LE1LD_1LC0LC_1RA0RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LF0RD_1RE1RD_1RC0RC_1LA0LG_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_1LE1LD_1LC1LG_1LC0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LF0RD_1RE1RD_1RC1RG_1RC0LG_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_14 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_1LE1LD_1LC1LG_1LD0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LF0RD_1RE1RD_1RC1RG_1RD0LG_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_15 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RD0LB_1LE0RC_1LG0RF_---1RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LD0RB_1RE0LC_1RG0LF_---1LA_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4392_16 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1LF0RG_1LF0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1RF0LG_1RF0RA_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_17 : ~halts (TM_from_str "1RB0RE_1RC0LD_0RD0RF_1LE1LD_1LB1LG_0RB0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0LD0LF_1RE1RD_1RB1RG_0LB0LB_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_18 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LF1RD_0LE1RG_1LC1LE_1RA0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RF1LD_0RE1LG_1RC1RE_1LA0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_19 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LG1RD_---1RE_1LF1RC_1RA0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RG1LD_---1LE_1RF1LC_1LA0RE_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_20 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LG1LD_1RE1LA_0LC0RA_1RD0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RG1RD_1LE1RA_0RC0LA_1LD0RD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_21 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LG1RD_---1RE_1LF1RC_1RA0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0RG1LD_---1LE_1RF1LC_1LA0RE_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_22 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1RD1RA_1LB0RE_1RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB0RD_1LD1LA_1RB0LE_1LG1LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4392_23 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1RE1LA_0RA1RE_1RE0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RB_1LE1RA_0LA1LE_1LE0RB_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4392_24 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1LC_0LE0LB_0RF1RA_1RA0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1RC_0RE0RB_0LF1LA_1LA0LD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
