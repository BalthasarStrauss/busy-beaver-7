(* CTL7D_2719.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2719) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1RC1LE_1LB0LD_---0LG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1LC1RE_1RB0RD_---0RG_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_01 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LF_0LE0LD_0LF1LB_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RF_0RE0RD_0RF1RB_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_02 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD0RG_1LD1RA_1RB0LF_0RC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD0LG_1RD1LA_1LB0RF_0LC0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2719_03 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD1LF_1RE1RF_---1RD_1LB0LC_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD1RF_1LE1LF_---1LD_1RB0RC_1LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1LF_---1RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1RF_---1LG_0LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RG_---1RC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LG_---1LC_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1LE1RE_0RB1RF_1RB0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1RE1LE_0LB1LF_1LB0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_07 : ~halts (TM_from_str "1RB1LC_0LC1RD_0RF1LD_1LE0LA_1LC0RA_---1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0LF1RD_1RE0RA_1RC0LA_---1LG_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_0RD0LD_1LA0LG_0RF1LA_1LF0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0LD0RD_1RA0RG_0LF1RA_1RF0RA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_0RD0LD_0RE1LA_1LC---_1RG0LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_0LD0RD_0LE1RA_1RC---_1LG0RE_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_1LE0RG_1LA0LD_1RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_1RE0LG_1RA0RD_1LA0LC_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2719_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LF_1RE0RA_1LC---_1LC1RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD0RF_1LE0LA_1RC---_1RC1LG_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_0RD1LF_1LD1RE_0RF1RA_---0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_0LD1RF_1RD1LE_0LF1LA_---0RG_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_13 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD1RE_1LA1LD_---1RF_1RC0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD1LE_1RA1RD_---1LF_1LC0RG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_14 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LG_0LE1RE_1RF1LA_1RD1RC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RG_0RE1LE_1LF1RA_1LD1LC_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_15 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_0LG1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_0RG1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_16 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LA_---0RE_1RA0LF_1RG1RD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RA_---0LE_1LA0RF_1LG1LD_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_17 : ~halts (TM_from_str "1RB1LC_1LA1LA_0LD1LA_1RE1RG_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_0RD1RA_1LE1LG_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RG1RB_1LF1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LG1LB_1RF1LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_1LE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_1RE1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_0RF0RE_0RG1LA_1LB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RE_0LF0LE_0LG1RA_1RB0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_0RB1RD_0LA0RF_1RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_0LB1LD_0RA0LF_1LG0RD_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2719_22 : ~halts (TM_from_str "1RB1LC_1LB1LC_1RD1LF_1RA1RE_0RG0RC_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RC_1LD1RF_1LA1LE_0LG0LC_0LA0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_23 : ~halts (TM_from_str "1RB1LC_1LC---_0RD0RA_1LF0LE_1LD0LA_1RG0RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LD0LA_1RF0RE_1RD0RA_1LG0LC_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2719_24 : ~halts (TM_from_str "1RB1LC_1LC---_0RG0LD_1LE0LA_0LF0RF_1RG1RB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG0RD_1RE0RA_0RF0LF_1LG1LB_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
