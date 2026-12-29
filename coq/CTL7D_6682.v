(* CTL7D_6682.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6682) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0RF_1RE---_1RB1RC_0LF0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0LF_1LE---_1LB1LC_0RF0RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_01 : ~halts (TM_from_str "1RB0LC_1LC0LF_1LA0LD_1RE0RA_1LD0LB_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1RA0RD_1LE0LA_1RD0RB_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6682_02 : ~halts (TM_from_str "1RB0LC_1LC1LE_0RD0LB_1RF1RE_1LB0RA_0RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_0LD0RB_1LF1LE_1RB0LA_0LB0LG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_---0LD_1LE0RF_1RF0LG_0LA0RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_---0RD_1RE0LF_1LF0RG_0RA0LD_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_04 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_0RE0RA_1RA1RF_1RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_0LE0LA_1LA1LF_1LG---_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6682_05 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RA1LC_0LE1LB_0RF1RA_1RD---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_0LA1RC_0RE1RB_0LF1LA_1LD---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_06 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD0RG_0LE1LA_0RF0LD_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD0LG_0RE1RA_0LF0RD_1LA0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_07 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LC0RB_1RB0LE_0LF1LB_0LG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1RC0LB_1LB0RE_0RF1RB_0RG1RB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6682_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1LG_0LE0LD_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1RG_0RE0RD_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0LG_1LE1LD_1RF1LA_---0RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0RG_1RE1RD_1LF1RA_---0LA_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RE_1LA0LA_1RB1RF_0RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LE_1RA0RA_1LB1LF_0LE1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RE_1RC0LA_1LF---_0RG0RB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LE_1LC0RA_1RF---_0LG0LB_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6682_12 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RE0LD_1LC0LF_0RF0RB_1RD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LE0RD_1RC0RF_0LF0LB_1LD0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LD_1RA1LC_---1LF_0RG0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RD_1LA1RC_---1RF_0LG0RC_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6682_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD---_1LA1RD_1RF1LE_1RG0LA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD---_1RA1LD_1LF1RE_1LG0RA_0LD0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_15 : ~halts (TM_from_str "1RB0LE_1LC1RC_0LE0LD_0LB0RF_0LF1LB_1RG0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_0RE0RD_0RB0LF_0RF1RB_1LG0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0LB_1LA1LB_0LF---_1LG0RA_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0RB_1RA1RB_0RF---_1RG0LA_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_17 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RF_1LE1RE_0LA0RD_1RB---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LF_1RE1LE_0RA0LD_1LB---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_18 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1LE1RE_0LA0RD_1RB---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_1RE1LE_0RA0LD_1LB---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_19 : ~halts (TM_from_str "1RB0LF_0LB1RC_0LD---_1LF0RE_1LC0RD_1RE0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0RD---_1RF0LE_1RC0LD_1LE0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_20 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RF_1LD1LE_0LA0LG_0RG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LF_1RD1RE_0RA0RG_0LG1RA_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_21 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB0RE_---0LA_1RB1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB0LE_---0RA_1LB1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LA_0LE---_0RA1LF_1LC0RF_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0RA_0RE---_0LA1RF_1RC0LF_0RA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_23 : ~halts (TM_from_str "1RB0LF_1LC---_0LA0LD_0RE0RG_0RF1RG_1LC1RE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RA0RD_0LE0LG_0LF1LG_1RC1LE_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6682_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0RF_---0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0LF_---0RG_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
