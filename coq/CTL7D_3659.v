(* CTL7D_3659.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3659) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LF_1RE0RA_1LF---_1LG1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RF_1LE0LA_1RF---_1RG1RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_0RE0RG_1LF---_1LC0LC_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LC_0LE0LG_1RF---_1RC0RC_1LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1LE0LF_1RD0LF_1LA0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1RE0RF_1LD0RF_1RA0RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LG_1LE---_1LA1RE_1LE1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RG_1RE---_1RA1LE_1RE1RF_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_04 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LD0LB_1RE1LA_1RC0RF_1LG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1RD0RB_1LE1RA_1LC0LF_1RG0LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3659_05 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RG_1RE1LA_0LA1LF_1LE0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LG_1LE1RA_0RA1RF_1RE0LD_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_06 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RB_1RE0RD_1RF0RC_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LB_1LE0LD_1LF0LC_1RA1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0LA_1RE1LA_1RG1LC_1RA1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0RA_1LE1RA_1LG1RC_1LA1RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_08 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LC0LD_0RE0LA_1RB---_1RG1RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RC0RD_0LE0RA_1LB---_1LG1LB_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LF1RD_0RB1LE_1LA0LC_1RG1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1RF1LD_0LB1RE_1RA0RC_1LG1RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_10 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_1RB1RE_1LF1RC_0LA1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_1LB1LE_1RF1LC_0RA1RG_1RF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_11 : ~halts (TM_from_str "1RB0LF_1LC---_1RF0LD_1LE1LC_1RF1LE_1RA1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LF0RD_1RE1RC_1LF1RE_1LA1LG_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_12 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LD1LD_0LE0RE_1RA0LA_0LG0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1RD1RD_0RE0LE_1LA0RA_0RG0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_13 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LD0RC_1RE0RF_0RB1LA_1RE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1RD0LC_1LE0LF_0LB1RA_1LE0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_1LA0LG_0LB0RA_1LA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_1RA0RG_0RB0LA_1RA0RD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_15 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LB_0RB1RE_0LA1RA_---1LG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RB_0LB1LE_0RA1LA_---1RG_1LE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1RD_1LA1LD_1RB1LE_1LE0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LD1LD_1RA1RD_1LB1RE_1RE0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_17 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1RC1LE_0LF---_1RG0LB_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1LC1RE_0RF---_1LG0RB_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_18 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RG1RD_1LD0RE_1LF1RC_1LA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_0LG1LD_1RD0LE_1RF1LC_1RA0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_19 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0LC_0RE0RA_1RE0RA_1LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD0RC_0LE0LA_1LE0LA_1RG0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_20 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_---1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_---1LG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_21 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_---0RB_1LA0LD_1LE0LG_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_---0LB_1RA0RD_1RE0RG_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3659_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LA0LC_1RF1RA_1LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RA0RC_1LF1LA_1RA1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_23 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1RD_1RB1RE_1LF0RC_1RD0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LD1LD_1LB1LE_1RF0LC_1LD0RA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3659_24 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_0LE0LA_1LD1LE_1LG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LC_0RE0RA_1RD1RE_1RG0RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
