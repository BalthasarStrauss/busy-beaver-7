(* CTL7D_924.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 924) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LA_0RE1RF_1LC1RE_1RE---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD0RA_0LE1LF_1RC1LE_1LE---_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_01 : ~halts (TM_from_str "1RB1LA_1LB1RC_0RG0RD_1LE1RA_0LF---_0LC0LF_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB1LC_0LG0LD_1RE1LA_0RF---_0RC0RF_1LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA1RE_---1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA1LE_---1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RA0LE_1LA0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LA0RE_1RA0RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RB0LE_1LC1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LB0RE_1RC1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1RE1LG_0RC0RF_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RB_1LE1RG_0LC0LF_1RB0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_06 : ~halts (TM_from_str "1RB1LA_1LC1LC_1LG1RD_0RC1LE_---0LF_1RD0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_1RG1LD_0LC1RE_---0RF_1LD0RD_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_07 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LA1LD_0RB1LF_0RE1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RE_1RA1RD_0LB1RF_0LE1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_08 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_1RA1LE_1LD0LF_0LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RB_1LA1RE_1RD0RF_0RG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_1RE1LF_1RA0RA_1LG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RC_1LE1RF_1LA0LA_1RG0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_11 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RG_---1LE_1RC1RF_0RD0LA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LG_---1RE_1LC1LF_0LD0RA_1LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_12 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RF_0LB0LE_1RA1LB_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LF_0RB0RE_1LA1RB_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_13 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0LA_1LA1RF_---0LF_0RB1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0RA_1RA1LF_---0RF_0LB1RG_1RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_14 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0LC_1RF1RE_1LC1RG_0RD0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD0RC_1LF1LE_1RC1LG_0LD0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_15 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0RE_1LE0LD_1LA0RF_0RG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0LE_1RE0RD_1RA0LF_0LG0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_16 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1RA0LE_1LD0LE_1LB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1LA0RE_1RD0RE_1RB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LG1LE_0LE0LF_1RF1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LB_1RD0LC_1RG1RE_0RE0RF_1LF1RC_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_18 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD1RC_1LE0LD_1LF1LD_1RC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD1LC_1RE0RD_1RF1RD_1LC0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_19 : ~halts (TM_from_str "1RB1LA_1RC1LB_1RD1RF_1LE1RF_1LA0LE_0RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1LD1LF_1RE1LF_1RA0RE_0LG0LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_924_20 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_0RG0LA_1RF1LD_---0RD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_0LG0RA_1LF1RD_---0LD_0RA1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_21 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LD_---0RD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RD_---0LD_1RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_924_22 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RG_---0RE_0RD1LF_0LA0RE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LG_---0LE_0LD1RF_0RA0LE_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_23 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RE_0LF0LE_0RA0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0LG_1RE0LE_0RF0RE_0LA0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_924_24 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0RD_0LB1LB_1RF0RC_1LB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LE0LD_0RB1RB_1LF0LC_1RB1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
