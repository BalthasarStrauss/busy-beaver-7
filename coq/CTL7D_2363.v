(* CTL7D_2363.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2363) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_00 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LD_1RB1LC_0RG1RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RD_1LB1RC_0LG1LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2363_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RE_1RA1LG_1RC0LF_1LE0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LE_1LA1RG_1LC0RF_1RE0LB_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_02 : ~halts (TM_from_str "1RB1LC_0LC0RA_0LE1LD_1LA0LF_---1RA_1LG0RF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LA_0RE1RD_1RA0RF_---1LA_1RG0LF_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_03 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LB_0LE0RG_0RA1RA_1RE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LD1RB_0RE0LG_0LA1LA_1LE0RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2363_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE0LF_0LD1LF_1LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RF_1RE0RF_0RD1RF_1RA1RG_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0RF_1RE1LG_1LA0LB_0RE0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD0LF_1LE1RG_1RA0RB_0LE0RD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_06 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0RB_0RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1LD0LB_0LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_07 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LG_0LE0LD_1RE0RF_1LG1RF_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RG_0RE0RD_1LE0LF_1RG1LF_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LG_1LE1RB_0LF0LE_1RF1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA1RG_1RE1LB_0RF0RE_1LF1LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0LA_1RF0LE_1RC1LE_1RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD0RA_1LF0RE_1LC1RE_1LG0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LA_---0RE_1LA1RF_0RE1RG_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RA_---0LE_1RA1LF_0LE1LG_0LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_1RG0LB_0RF0RC_0RA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_1LG0RB_0LF0LC_0LA1LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_12 : ~halts (TM_from_str "1RB1LC_1LC0LD_1RF1LA_---0LE_1RF0LF_0RG1LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RD_1LF1RA_---0RE_1LF0RF_0LG1RD_0RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2363_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LE1LD_1LC1LA_0RF1RG_0RD---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0RE1RD_1RC1RA_0LF1LG_0LD---_1LE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LA1RA_0RD0LF_1RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RA1LA_0LD0RF_1LD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_15 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LE0LF_0RA0RF_0LB0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0RD_1RE0RF_0LA0LF_0RB0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_16 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_0LE1LA_1RF0LE_1LD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG0RD_0RE1RA_1LF0RE_1RD1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2363_17 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE1RD_1LG0RB_0LA0LF_1RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0RE1LD_1RG0LB_0RA0RF_1LA0RD_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_18 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD1LB_1RE0LA_0RA1RF_0RG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD1RB_1LE0RA_0LA1LF_0LG1LB_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_19 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RE_---1LE_0LA1RF_0LD0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LE_---1RE_0RA1LF_0RD0LA_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_20 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC1LF_---1RB_0RE1RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC1RF_---1LB_0LE1LG_0LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_21 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA0RF_1LE0LB_1LB1LD_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA0LF_1RE0RB_1RB1RD_1LG1LC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_22 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD0RF_1LE0LG_0LA0LD_0RB0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_1RD0LF_1RE0RG_0RA0RD_0LB0LE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2363_23 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1LE0LG_0LF0LE_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1RE0RG_0RF0RE_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2363_24 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_1RE0LA_---0RF_1LC1RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LG_1LE0RA_---0LF_1RC1LA_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
