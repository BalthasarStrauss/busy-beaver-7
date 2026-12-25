(* CTL7D_602.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 602) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_00 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD1LF_0RE0RA_1LE1LF_1RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD1RF_0LE0LA_1RE1RF_1LA0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_01 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LG_0LA0LE_1LC0RF_1LC0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RG_0RA0RE_1RC0LF_1RC0RA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_02 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD1LE_1RE0LF_1LF0RA_0LA1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD1RE_1LE0RF_1RF0LA_0RA1RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_03 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RB1LC_1RF0RB_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LB1RC_1LF0LB_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_04 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD1RG_0LE1LD_0RF0RG_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD1LG_0RE1RD_0LF0LG_1LG---_0LA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_05 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0LA_0RA0LE_0LD1LD_1RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0RA_0LA0RE_0RD1RD_1LG---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_06 : ~halts (TM_from_str "1RB0LC_0LA0RE_1RD1LA_1LC0RF_1RC0LA_1RD0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1LD1RA_1RC0LF_1LC0RA_1LD0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_602_07 : ~halts (TM_from_str "1RB0LC_0LC0RD_---1RD_1LE0RG_0LG0LF_1RA1LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_---1LD_1RE0LG_0RG0RF_1LA1RF_1LC1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_08 : ~halts (TM_from_str "1RB0LC_0LC1LC_---0LD_1LE1LA_0RF1LD_0LG1RF_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_---0RD_1RE1RA_0LF1RD_0RG1LF_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_09 : ~halts (TM_from_str "1RB0LC_0LC1LE_1RD1LC_1RE0RB_1LA0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RE_1LD1RC_1LE0LB_1RA0LF_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_10 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0RG_1RF1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0LG_1LF1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_11 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RG_1LE1LD_0LA1LF_0LG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LG_1RE1RD_0RA1RF_0RG---_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LG---_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RG---_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_13 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LC_1LE---_0LF0LE_1LA1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1LD0RC_1RE---_0RF0RE_1RA1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_602_14 : ~halts (TM_from_str "1RB0LC_0RC1LD_0LD0RG_1LE0LC_1RF0LB_1RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_0RD0LG_1RE0RC_1LF0RB_1LA0LE_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_15 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD0LF_1LB0RE_0LB1RA_0LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1LD0RF_1RB0LE_0RB1LA_0RE0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_16 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RE_1LA0LD_0RG1RF_1RB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LE_1RA0RD_0LG1LF_1LB---_1LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_17 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1RG_1RE0RF_0LF---_0LA1LF_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1LG_1LE0LF_0RF---_0RA1RF_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_18 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_1LA1RE_0RG1RF_0LD1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_1RA1LE_0LG1LF_0RD1RG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_19 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LA0RA_1LD0RF_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RA0LA_1RD0LF_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_20 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RG_1LB1LA_---0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LG_1RB1RA_---0LF_1LC1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_21 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LA_0RE1LC_1LC1RF_0RE1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RA_0LE1RC_1RC1LF_0LE1LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_22 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD---_0RE1LA_0RB1RF_0LD0RF_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD---_0LE1RA_0LB1LF_0RD0LF_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_602_23 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_0LB---_1RF1RD_0RG0RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD1RG_0RB---_1LF1LD_0LG0LB_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_602_24 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1RE0RG_1RF0RD_1RB1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1LE0LG_1LF0LD_1LB1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
