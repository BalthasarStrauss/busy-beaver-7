(* CTL7D_6812.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6812) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6812_00 : ~halts (TM_from_str "1RB0RE_0LC1RD_---1LA_1RA1LA_0RD1LF_0LG0RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_---1RA_1LA1RA_0LD1RF_0RG0LF_0RE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6812_01 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1RC_0RF0LE_1LB0LB_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_1RD1LC_0LF0RE_1RB0RB_1LA1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6812_02 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD1LB_1RA0LF_0RF1RG_1RB0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_1RD1RB_1LA0RF_0LF1LG_1LB0RC_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_03 : ~halts (TM_from_str "1RB0RE_0RC1LG_0LD0RD_1LA0LF_1RA1LF_1LC---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_0RD0LD_1RA0RF_1LA1RF_1RC---_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_04 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LC1RD_---1LE_0RF0LF_1LG1LA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RC1LD_---1RE_0LF0RF_1RG1RA_0LF1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_05 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD1RA_1LC1RD_0RF0RG_0RB0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD1LA_1RC1LD_0LF0LG_0LB0RB_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_06 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0LD_0LC0LB_1RC1RF_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LA0RD_0RC0RB_1LC1LF_0RF0LG_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_07 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0LD_0LC0LB_1RC1RF_1LF0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LA0RD_0RC0RB_1LC1LF_1RF0LG_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_08 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RE1RD_0RF0LA_0LF1RC_1LB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LE1LD_0LF0RA_0RF1LC_1RB1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6812_09 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA0LF_0RG1RA_0LC---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD1RB_1LA0RF_0LG1LA_0RC---_1LG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LA0LD_1RE---_1RF1LG_0LA0RB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RA0RD_1LE---_1LF1RG_0RA0LB_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LG1RD_1RA1LD_0RC1LF_0LB0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RG1LD_1LA1RD_0LC1RF_0RB0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_12 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LA0RD_0RG1RE_1LB0RC_0LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RA0LD_0LG1LE_1RB0LC_0RE0RE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LC1LD_1RA1RB_0LD1LF_0RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RC1RD_1LA1LB_0RD1RF_0LC0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_14 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RC1LB_1RE1LG_---1RF_1LG1RA_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LC1RB_1LE1RG_---1LF_1RG1LA_0RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_15 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LA1LA_1LD0RB_0LE1LF_0LG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RA1RA_1RD0LB_0RE1RF_0RG0RF_0LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_16 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RD0RB_0LG0LF_1LE0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LD0LB_0RG0RF_1RE0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LD_1LE0LC_1RA0RF_0RA---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RD_1RE0RC_1LA0LF_0LA---_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_18 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LC1LD_1RF1RA_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RC1RD_1LF1LA_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_19 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_0LE---_0LF1RE_1RG1LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_0RE---_0RF1LE_1LG1RB_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_20 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0LG_---1RE_1RA1RF_1LF0LC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0RG_---1LE_1LA1LF_1RF0RC_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_21 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LC_1LE1RD_---1LF_0RG1LC_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RC_1RE1LD_---1RF_0LG1RC_1LA1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_22 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LC1LD_1RB1RA_---0RF_0RC0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RC1RD_1LB1LA_---0LF_0LC0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6812_23 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LD_0RE1LC_1RA1LF_1RD0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RD_0LE1RC_1LA1RF_1LD0LG_0LC1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6812_24 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LD_1LE0RE_0RA0LD_1LB1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RD_1RE0LE_0LA0RD_1RB1LG_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
