(* CTL7D_883.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 883) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_00 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RF0LD_1LE1RC_1LB0LG_1RD1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_0LF0RD_1RE1LC_1RB0RG_1LD1RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_01 : ~halts (TM_from_str "1RB1LB_0LC0LE_1RF0LD_1RE1RD_0LA0RA_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_1LF0RD_1LE1LD_0RA0LA_1LG---_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_02 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE1RD_1RC0RF_1LF0LA_1RD1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE1LD_1LC0LF_1RF0RA_1LD1RF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_03 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RD1LC_1LF1RE_0RD1RE_1LA---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_1LD1RC_1RF1LE_0LD1LE_1RA---_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_04 : ~halts (TM_from_str "1RB1LB_0LC0RC_1RE1LD_1LA0LG_0RF---_1RG1RF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LC_1LE1RD_1RA0RG_0LF---_1LG1LF_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_05 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1LB_0RE1RF_---1LC_0RB0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA1RB_0LE1LF_---1RC_0LB0LG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_06 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1LD_1RE0LD_0LA0RF_0RB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA1RD_1LE0RD_0RA0LF_0LB1LG_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1RD_1LD1LA_1RG0RF_1LB1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RD1LD_1RD1RA_1LG0LF_1RB1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_883_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RA1LD_1LB0LD_0LD0RF_1RG---_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1LA1RD_1RB0RD_0RD0LF_1LG---_1LE1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RB1LD_1LC0RA_1RG1RF_1RD1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1LB1RD_1RC0LA_1LG1LF_1LD1LA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_10 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LE0RD_0RB1RA_1LF0LG_1RC1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RE0LD_0LB1LA_1RF0RG_1LC1RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_11 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_12 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RF0LD_1LE0RB_0RA1LD_1RD---_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LG_1LF0RD_1RE0LB_0LA1RD_1LD---_0LF1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_13 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LB_0RE0RF_1RA1RD_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RB_0LE0LF_1LA1LD_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_14 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LC_0RE0LB_1RF0LC_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RC_0LE0RB_1LF0RC_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_15 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RE1LD_1RE0RG_0RF0LB_1LD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LE1RD_1LE0LG_0LF0RB_1RD1LG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_16 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RF0RD_0LE1RC_1LC---_0RG0LB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LF0LD_0RE1LC_1RC---_0LG0RB_1RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_17 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RF0RD_0LE1RC_1LC1RG_0RE0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LF0LD_0RE1LC_1RC1LG_0LE0RB_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_883_18 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RF1LD_1RE0RG_0RC1LA_1RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LF1RD_1LE0LG_0LC1RA_1LG---_0RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_19 : ~halts (TM_from_str "1RB1LB_0LC1LD_1LF1LA_0LC1RE_0RG0RB_1RD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_1RF1RA_0RC1LE_0LG0LB_1LD1RF_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_20 : ~halts (TM_from_str "1RB1LB_0LC1LD_1RE0LD_1LA0LC_0RF1RF_1RG0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_1LE0RD_1RA0RC_0LF1LF_1LG0LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_21 : ~halts (TM_from_str "1RB1LB_0LC1LE_---0RD_1LA0RG_1LG0LF_1LG0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RE_---0LD_1RA0LG_1RG0RF_1RG0RB_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_22 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD1LC_1RE0LD_1RA0RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LD1RC_1LE0RD_1LA0LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_23 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RE0RD_1LB1RA_1LB0RF_1RG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LE0LD_1RB1LA_1RB0LF_1LG0RB_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_883_24 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RE0RD_1LB1RA_1LD0RF_1RG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RF_1LE0LD_1RB1LA_1RD0LF_1LG0RB_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
