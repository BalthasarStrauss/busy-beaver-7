(* CTL7D_2158.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2158) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD---_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD---_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD---_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LC_---1LE_1RB0LF_1RG1LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RC_---1RE_1LB0RF_1LG1RC_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LE_1RB0LC_1LF1LG_1LC0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RE_1LB0RC_1RF1RG_1RC0RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LF_1RF1LE_---0LF_1RB1LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RF_1LF1RE_---0RF_1LB1RC_1LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_0LA0LE_1LG1RF_0RE---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_0RA0RE_1RG1LF_0LE---_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1LE0LD_1LB0LC_0RD0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LF_1RE0RD_1RB0RC_0LD0LB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1LE0LE_1RB0LD_0LG---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LF_1RE0RE_1LB0RD_0RG---_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD---_0LE1LD_0RA1LF_0LE0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD---_0RE1RD_0LA1RF_0RE0RF_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD---_0LE1LD_1LA1LF_0LE0LF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD---_0RE1RD_1RA1RF_0RE0RF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LA_1LE0RD_1RB0LF_1LE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RA_1RE0LD_1LB0RF_1RE0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC1RB_1LB1LF_0LB0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RE_1RC1LB_1RB1RF_0RB0RC_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_0RE0LA_1RF1RA_1LC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RF_0LE0RA_1LF1LA_1RC0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_0RE0LB_1RF1RA_1LC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RF_0LE0RB_1LF1LA_1RC0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_15 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1RA0RC_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2158_16 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0RA_0LE0LF_---1LF_1LA0LD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0LA_0RE0RF_---1RF_1RA0RD_0LB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_17 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0RD_1LE1RF_1RA0LD_0LE1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0LD_1RE1LF_1LA0RD_0RE1LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1LD_1LE0RF_1RB0LF_1LE0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1RD_1RE0LF_1LB0RF_1RE0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_19 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RB_1LE0LD_1LB0LF_0LF1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LB_1RE0RD_1RB0RF_0RF1RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_20 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RD_1RB0LF_1LE0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LD_1LB0RF_1RE0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RD_1RB0LF_1LE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LD_1LB0RF_1RE0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RD_1RB0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LD_1LB0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2158_23 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD0LG_1LD1LE_0LF0LF_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_0RD0RG_1RD1RE_0RF0RF_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2158_24 : ~halts (TM_from_str "1RB1RG_1RC0RB_0RD0RA_1RE0LE_1LD1LF_0LD1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_0LD0LA_1LE0RE_1RD1RF_0RD1RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
