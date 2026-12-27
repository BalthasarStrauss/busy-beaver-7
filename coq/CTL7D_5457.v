(* CTL7D_5457.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5457) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_00 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD0RA_0LC1RE_1RA0LF_0RB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LD0LA_0RC1LE_1LA0RF_0LB1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_01 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD0RC_1LE0RF_0LE0RB_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD0LC_1RE0LF_0RE0LB_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_02 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA1RF_0LE1LG_0RE0RB_1RC0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA1LF_0RE1RG_0LE0LB_1LC0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5457_03 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LD0RA_1LE1LD_0RC0LA_0RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0RD0LA_1RE1RD_0LC0RA_0LG0RD_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_04 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RF_1LE1RG_0LD0LA_0RB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LF_1RE1LG_0RD0RA_0LB0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_05 : ~halts (TM_from_str "1RB1LC_1LC---_0RG1RD_1RG0LE_1LF1LE_0LC0LA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG1LD_1LG0RE_1RF1RE_0RC0RA_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_06 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LB0LD_1LE1LD_0RF1RB_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RB0RD_1RE1RD_0LF1LB_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0LF_0RE0LD_1RB0RB_0LG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0RF_0LE0RD_1LB0LB_0RG1RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5457_08 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD1RE_1LA1RG_---0RF_1LB0RB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD1LE_1RA1LG_---0LF_1RB0LB_1LD0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_09 : ~halts (TM_from_str "1RB1LD_0LC0LB_0RE1RD_1RE1RG_1LF0RA_0RG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RB_0LE1LD_1LE1LG_1RF0LA_0LG1RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5457_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_---0LD_1LE1LG_0RB0LB_1RA1RF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---0RD_1RE1RG_0LB0RB_1LA1LF_0LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_11 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RC_1LE1LA_1RD0RC_---1LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LC_1RE1RA_1LD0LC_---1RG_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1RE1LD_---0RF_0RB0LG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1LE1RD_---0LF_0LB0RG_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5457_13 : ~halts (TM_from_str "1RB1LD_1LC0LB_---1LD_0LE1LE_0RF0LD_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_---1RD_0RE1RE_0LF0RD_0LG1LG_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_14 : ~halts (TM_from_str "1RB1LD_1LC0RB_1LE0LD_1LA1RG_0LC1LF_1RF1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1RE0RD_1RA1LG_0RC1RF_1LF1LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_15 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0LG0LC_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_0RG0RC_0RF---_1LG0LG_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_16 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_0RE0LC_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RG0LA_1RE---_1RF0LB_0LE0RC_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5457_17 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA1LB_1RE1RC_---1RF_1RB0LB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA1RB_1LE1LC_---1LF_1LB0RB_0LD1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RB_0LE1LE_0LF1RA_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LB_0RE1RE_0RF1LA_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_19 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_1LG1RB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_1RG1LB_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_20 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RC_0LC1LE_0LF0LG_1RC---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LC_0RC1RE_0RF0RG_1LC---_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_21 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA1RF_0LC1RC_---1RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA1LF_0RC1LC_---1LG_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_22 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RD1LD_0RA1LE_0LB---_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0LD1RD_0LA1RE_0RB---_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_23 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE0LF_1LB0RG_0LA0LB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE0RF_1RB0LG_0RA0RB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5457_24 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LA1LA_1LC1RF_1RB1LC_---1RG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0RA1RA_1RC1LF_1LB1RC_---1LG_0RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
