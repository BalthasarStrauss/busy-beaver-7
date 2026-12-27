(* CTL7D_4815.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4815) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4815_00 : ~halts (TM_from_str "1RB0RC_1LA1RA_---1RD_1LE0LB_0LF0LE_0RB1LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_---1LD_1RE0RB_0RF0RE_0LB1RG_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_01 : ~halts (TM_from_str "1RB0RC_1LA1RC_1LG0LD_1RE1LD_0RF1LC_0RB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LC_1RG0RD_1LE1RD_0LF1RC_0LB0RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_02 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LC_0RE1LB_---1RF_0RB1RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RC_0LE1RB_---1LF_0LB1LG_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0RD_1LE1RD_1LF0LE_1RA1LE_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LG0LD_1RE1LD_1RF0RE_1LA1RE_1LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_04 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LB1LD_0RE0LF_---1RA_1LD1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RB1RD_0LE0RF_---1LA_1RD1RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1RA_0RB1LE_1LF0RG_1RA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD1LA_0LB1RE_1RF0LG_1LA1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LG1LD_1LE1LF_1RA0LE_0LA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RG1RD_1RE1RF_1LA0RE_0RA0LB_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4815_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD0LD_0RE0LC_0LB1RA_0RE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD0RD_0LE0RC_0RB1LA_0LE1LG_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE0LF_1RG1LF_1LE0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE0RF_1LG1RF_1RE0LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE1LC_1RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE1RC_1LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4815_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_0LE0LD_1RC0LA_0RG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_0RE0RD_1LC0RA_0LG---_1LB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC1LE_1LF0RF_---0LG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC1RE_1RF0LF_---0RG_0RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1LC_1RA1LF_0RG1LA_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1RC_1LA1RF_0LG1RA_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LC0LE_1RE1LD_1RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RC0RE_1LE1RD_1LF1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4815_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RF0LD_1LE1LD_0LF0LG_1RA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LF0RD_1RE1RD_0RF0RG_1LA0RB_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_15 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_0LF0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_0RF0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_16 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LB_0RE1RC_1LE0LF_0RC0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RG_1LD0RB_0LE1LC_1RE0RF_0LC0RA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_17 : ~halts (TM_from_str "1RB0RD_0LC1RB_0LD1LC_1RE0LE_1RF1LG_1RB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_0RD1RC_1LE0RE_1LF1RG_1LB0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_18 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LA1RC_1LE1RD_1LA0LE_0RC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0RA1LC_1RE1LD_1RA0RE_0LC0LG_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_19 : ~halts (TM_from_str "1RB0RD_0RC1LD_0RD0LF_1LE1RA_1LC1LG_1LC1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_0LD0RF_1RE1LA_1RC1RG_1RC1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_20 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LB1LD_0RE1LG_---1RF_0LD0RA_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RB1RD_0LE1RG_---1LF_0RD0LA_0RG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_21 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RD_1LC0RE_1LD1RG_0LG1LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RF0LD_1RC0LE_1RD1LG_0RG1RC_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_22 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RA0RD_1LF0RC_1LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_1LA0LD_1RF0LC_1RB0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_23 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RD0LB_1RA0RD_1LF0RD_1LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LD0RB_1LA0LD_1RF0LD_1RB0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4815_24 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LE0RA_1RC0LE_1LF0LB_1LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RE0LA_1LC0RE_1RF0RB_1RD1RG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
