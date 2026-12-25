(* CTL7D_1028.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1028) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_00 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RG1RD_---1LA_1LF0LD_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LG1LD_---1RA_1RF0RD_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_1RA0LB_1RC1RF_0RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RC1RA_1LA0RB_1LC1LF_0LG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RF0LD_0LE---_0LF0LG_1RC0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LF0RD_0RE---_0RF0RG_1LC0LA_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1028_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RF1RD_0RF0LE_0LA0LB_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LF1LD_0LF0RE_0RA0RB_1RA1LG_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1RC1LE_1RF0LD_0LA1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LG_1LC1RE_1LF0RD_0RA1RF_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_05 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LE0LA_0RF1LF_0RD1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RE0RA_0LF1RF_0LD1RG_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_06 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RE_0LE1LD_1RF0LF_1RG1LA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LE_0RE1RD_1LF0RF_1LG1RA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_07 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD0RG_1RF1RE_1RD1LA_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1RD0LG_1LF1LE_1LD1RA_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_08 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LF_0LA0LA_0LB1RG_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1RF_0RA0RA_0RB1LG_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_09 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_1RA1LB_0LD0LB_0RD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_1LA1RB_0RD0RB_0LD0LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_1RF1LB_1LF1RG_1RA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_1LF1RB_1RF1LG_1LA0RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RB_0LA0LF_1LE1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LB_0RA0RF_1RE1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1RE1LE_1LF0RF_1LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1LE1RE_1RF0LF_1RA0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LA_1LA1RE_0RG0RF_1LD0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0RA_1RA1LE_0LG0LF_1RD0LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RC_1RB0LA_1LA1LF_0LG1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LC_1LB0RA_1RA1RF_0RG1LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LA1LA_1LA0LA_0RD1RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RA1RA_1RA0RA_0LD1LG_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1RA1LA_1LA0LA_1RB0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1LA1RA_1RA0RA_1LB0LG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LD_0LE1LC_0RF1LD_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RD_0RE1RC_0LF1RD_1LG---_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RA_1LE1LE_1LA0LD_1LB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LA_1RE1RE_1RA0RD_1RB0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RE_1LA0RG_1LA0LA_1RB0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LE_1RA0LG_1RA0RA_1LB0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE1RA_1LA0LF_1LE0RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1RE1LA_1RA0RF_1RE0LD_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LE0LA_1RA0LA_0RD0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_0RE0RA_1LA0RA_0LD0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1028_22 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RD_1LD0RB_1RF1LE_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LD_1RD0LB_1LF1RE_1LG1RB_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RD_1LB0RF_0LA1LA_0LG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD0LD_1RB0LF_0RA1RA_0RG0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1028_24 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1RE1RF_1LB---_0RA0LB_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LG_1LE1LF_1RB---_0LA0RB_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
