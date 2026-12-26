(* CTL7D_1955.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1955) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1RA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1LA0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG1LD_1RE0LC_---0LA_0LA0RD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG1RD_1LE0RC_---0RA_0RA0LD_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1LE0LA_1RF0LC_1RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RF0RD_1RE0RA_1LF0RC_1LA0RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LE---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_05 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_0RB0LE_0RF0LC_1RE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_0LB0RE_0LF0RC_1LE0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RE1LD_0LB1LF_0RA1RE_---0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LE1RD_0RB1RF_0LA1LE_---0RG_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_07 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LA1LD_1LC0LG_1LG0LF_0LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RA1RD_1RC0RG_1RG0RF_0RC1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1955_08 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LA1LB_0RF0RG_0RB1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RA1RB_0LF0LG_0LB1LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_09 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RG_1LE0RF_1LF0LB_0RD0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LG_1RE0LF_1RF0RB_0LD0RA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_10 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0RA_1RE---_1LB1RB_1LD0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0LA_1LE---_1RB1LB_1RD0RG_1RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_11 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1RG_1RA0RE_1RD0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1LG_1LA0LE_1LD0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1955_12 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LD_1LA1LC_0RF1LB_---1LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RD_1RA1RC_0LF1RB_---1RG_1RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_13 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RF0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_14 : ~halts (TM_from_str "1RB1RB_1LC0LB_0RD1LA_1RA1RE_1RF0RG_1RE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RB_0LD1RA_1LA1LE_1LF0LG_1LE0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_15 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_0RE1LF_1LA1RE_0LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_0LE1RF_1RA1LE_0RG0RB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_16 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LG_1LE1LD_1RA0LE_1LB0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RG_1RE1RD_1LA0RE_1RB0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_17 : ~halts (TM_from_str "1RB1RC_0LB0LC_1RD---_0RE0LG_0RF0RG_1LF0LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0RC_1LD---_0LE0RG_0LF0LG_1RF0RA_1RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_18 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LB0RD_1LE1RA_1LF0LF_1RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1RB0LD_1RE1LA_1RF0RF_1LA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_19 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1RA0RE_0LF1LE_0LD1LE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1LA0LE_0RF1RE_0RD1RE_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_20 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD0LB_1RA0LE_1LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_1RD0RB_1LA0RE_1RC0RF_1RE1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_21 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RD_0LE0LD_0RG1LF_0LC0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LD_0RE0RD_0LG1RF_0RC0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_22 : ~halts (TM_from_str "1RB1RC_0RC1LG_1RD0RA_1LE0LB_1LF1RE_0LA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_1LD0LA_1RE0RB_1RF1LE_0RA0RE_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1955_23 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1RA_0RA0LE_0LA0LE_0RB0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1LA_0LA0RE_0RA0RE_0LB0LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1955_24 : ~halts (TM_from_str "1RB1RC_1LA0LF_1LF1RD_0RE1LB_1LC1RG_---0LA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_1RF1LD_0LE1RB_1RC1LG_---0RA_0LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
