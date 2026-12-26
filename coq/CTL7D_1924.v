(* CTL7D_1924.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1924) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_00 : ~halts (TM_from_str "1RB0LA_1RC1LG_1RD---_0RE1RA_0LF0RB_1LG1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1LD---_0LE1LA_0RF0LB_1RG1RF_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_01 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RA_0LB1LE_1RF1LD_---0RC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LA_0RB1RE_1LF1RD_---0LC_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_02 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0LC_1LE0RE_1RF1LC_1RB0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0RC_1RE0LE_1LF1RC_1LB0LD_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_03 : ~halts (TM_from_str "1RB0LB_0LC0RC_1RA1LD_0LE0LF_1LB1RB_1LG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_1LA1RD_0RE0RF_1RB1LB_1RG---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_04 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC1LE_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1RE1RA_0RC1RE_1LG1LC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1LB_1LE---_1RB1LG_0RG1LA_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1RB_1RE---_1LB1RG_0LG1RA_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_06 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RG_1RE1LA_0RF0RD_1LG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LG_1LE1RA_0LF0LD_1RG1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_07 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LB1RD_1RE1RG_0LF1LC_0RA1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RB1LD_1LE1LG_0RF1RC_0LA1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_08 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_0LE0LG_1LF1RE_0LA1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_0RE0RG_1RF1LE_0RA1RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_09 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_0LE1LG_1LF1RE_0LA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_0RE1RG_1RF1LE_0RA1RF_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_10 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD1RG_1LE0RD_0RB0LF_0LE0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LA_1LD1LG_1RE0LD_0LB0RF_0RE0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_11 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1LE---_0RF0LE_0LG1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1RE---_0LF0RE_0RG1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1924_12 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD1RG_1LE0RB_0LG0LF_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_1LD1LG_1RE0LB_0RG0RF_1RG---_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1924_13 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD0RF_1RC1LE_1LA0LD_0RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1RD0LF_1LC1RE_1RA0RD_0LG1LB_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_14 : ~halts (TM_from_str "1RB0LB_1LC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_15 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD1LC_1RB0RE_0RC0LF_1LA---_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1LD1RC_1LB0LE_0LC0RF_1RA---_0RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE0LD_0LB1LA_1RB1LF_1RG---_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE0RD_0RB1RA_1LB1RF_1LG---_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_17 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE0LG_1LA0LE_1RB0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE0RG_1RA0RE_1LB0LC_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1924_18 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE1LG_1LA0LE_1RB0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE1RG_1RA0RE_1LB0LC_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_19 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_0RE0LG_1RC1RE_0RA0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_0LE0RG_1LC1LE_0LA0LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_20 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RC0RD_1RE1LD_---1RF_1LB0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LC0LD_1LE1RD_---1LF_1RB0LG_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_21 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RF0RD_0RG0LE_1RC1LE_1LG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LF0LD_0LG0RE_1LC1RE_1RG0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_22 : ~halts (TM_from_str "1RB0LB_1LC1RC_1LE1LD_0RA0LC_1RF1RG_---1RE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_1RE1RD_0LA0RC_1LF1LG_---1LE_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_23 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA1RA_1RE---_1LF0RC_1RG0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA1LA_1LE---_1RF0LC_1LG0RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1924_24 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LF1LD_0LE1LC_1LA0LG_1RA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RF1RD_0RE1RC_1RA0RG_1LA0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
