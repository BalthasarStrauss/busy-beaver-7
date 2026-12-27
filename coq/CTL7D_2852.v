(* CTL7D_2852.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2852) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_00 : ~halts (TM_from_str "1RB0LE_1LC0RB_0RE0LD_1RA1LF_0LG0LD_1LB0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0LE0RD_1LA1RF_0RG0RD_1RB0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RG0LD_1RA0LC_0RF1RG_0LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LG0RD_1LA0RC_0LF1LG_0RC0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_02 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LD1LB_1LE---_1RF0LG_0RA0RE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0RD1RB_1RE---_1LF0RG_0LA0LE_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA0LD_1RE0LB_1LF1RG_---0LG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA0RD_1LE0RB_1RF1LG_---0RG_0LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0LD_0LE0LC_1RF1LG_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0RD_0RE0RC_1LF1RG_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_05 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_0RG0RB_0LD1LF_0LE0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_0LG0LB_0RD1RF_0RE0RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2852_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_0LF1RC_0LF1LG_1RA1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_0RF1LC_0RF1RG_1LA1RC_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_1LB1RA_1RC1RF_0RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RC1RA_1RB1LA_1LC1LF_0LG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_08 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_0RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_09 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RA_1LE---_1LB1LF_1LG1RF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LA_1RE---_1RB1RF_1RG1LF_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_10 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0LF_1LE1LD_1RF0LC_1LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD0RF_1RE1RD_1LF0RC_1RG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_11 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD---_1LA1LE_1LF0RF_1RG1LC_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD---_1RA1RE_1RF0LF_1LG1RC_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1RE0RG_1LF0RB_1LB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1LE0LG_1RF0LB_1RB0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LB_1LA1RF_1LA0LA_1RG---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RB_1RA1LF_1RA0RA_1LG---_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RF_1LA1RB_1LA0LA_1RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LF_1RA1LB_1RA0RA_1LG---_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_15 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RB_1LA0LF_1RF1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LB_1RA0RF_1LF1RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RF_1LA0LA_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LF_1RA0RA_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_17 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_1LD0LA_0LG1RD_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_1RD0RA_0RG1LD_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0LB_1LD1RA_1LF0LA_0RD1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0RB_1RD1LA_1RF0RA_0LD1RE_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RC_1LF1LA_1LD---_1LG1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LC_1RF1RA_1RD---_1RG1RC_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_20 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1RG_1LA0LD_1RF1LB_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1LG_1RA0RD_1LF1RB_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_21 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_22 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LG1LF_1LE0RB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RG1RF_1RE0LB_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_23 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2852_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LB_1LE1LE_1LA0LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RB_1RE1RE_1RA0RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
