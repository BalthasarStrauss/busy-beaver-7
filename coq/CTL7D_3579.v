(* CTL7D_3579.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3579) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RE0RC_0RA---_1LG1LB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LE0LC_0LA---_1RG1RB_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_---1LD_0LE1LB_0LF1LF_0LG1RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_---1RD_0RE1RB_0RF1RF_0RG1LF_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE0RD_0LC0RC_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE0LD_0RC0LC_1RA1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LB0LD_1LE0LG_1LF1LB_1RA0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RB0RD_1RE0RG_1RF1RB_1LA0RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RD1LC_1RB0LE_1LF---_1RA0LD_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_0LD1RC_1LB0RE_1RF---_1LA0RD_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1LA0LG_0RF0RA_0LG---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1RA0RG_0LF0LA_0RG---_1RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3579_06 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LA1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_07 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LE_1RC0LC_1LC1LF_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RE_1LC0RC_1RC1RF_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_08 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB1RG_0LC0LE_1LF1LD_1RF1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RB1LG_0RC0RE_1RF1RD_1LF1RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD0LE_1RE1RA_1LC0LF_0LE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1LD0RE_1LE1LA_1RC0RF_0RE0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_10 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RF0RD_1LE1RC_1LB1LB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LF0LD_1RE1LC_1RB1RB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_11 : ~halts (TM_from_str "1RB0RB_0LC1LE_---1RD_1LA0RE_0LF1LE_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RE_---1LD_1RA0LE_0RF1RE_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3579_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RG_1LE1RD_0RB1LF_1LE0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1LG_1RE1LD_0LB1RF_1RE0RF_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_13 : ~halts (TM_from_str "1RB0RB_1LB0RC_0LD1LC_1RE0LE_1RF1LG_1LC1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0LC_0RD1RC_1LE0RE_1LF1RG_1RC1RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_14 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RF1LD_1RA0LG_1RC---_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LF1RD_1LA0RG_1LC---_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_15 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA1RD_0RB1LE_---1LA_0LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA1LD_0LB1RE_---1RA_0RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_16 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RD1LD_1RA0LD_1RF1LA_1RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LD1RD_1LA0RD_1LF1RA_1LA1LG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_17 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0LD_0LE1LG_1RF0LD_0RE1LB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_---0RD_0RE1RG_1LF0RD_0LE1RB_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_18 : ~halts (TM_from_str "1RB0RB_1LC1LB_1LD1LA_1RE0LB_---0RF_0LB0RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_1RD1RA_1LE0RB_---0LF_0RB0LG_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LA1LD_0LE1LG_0LF0LE_1RF0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RA1RD_0RE1RG_0RF0RE_1LF0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_20 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_21 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1RD1LE_0LF0LG_1LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1LD1RE_0RF0RG_1RA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_22 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1LG0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3579_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB0LF_1LG0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB0RF_1RG0LF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3579_24 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LF0LD_1LE1RB_1RB1RA_0LG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RF0RD_1RE1LB_1LB1LA_0RG0RA_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
