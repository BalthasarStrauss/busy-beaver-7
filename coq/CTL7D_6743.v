(* CTL7D_6743.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6743) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_00 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_1RG1RF_---1RE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_1LG1LF_---1LE_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_01 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6743_02 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1LC_1RE0LC_---0RF_1LB1RA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RD1RC_1LE0RC_---0LF_1RB1LA_1LF1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_03 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1LC_1LE0LG_1RF1LC_1RA0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0RD1RC_1RE0RG_1LF1RC_1LA0LF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_04 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RG_0RE0LE_1LE1LF_1RB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD1LG_0LE0RE_1RE1RF_1LB1LA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6743_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD---_1LE0LF_1RE1LD_0RA1LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD---_1RE0RF_1LE1RD_0LA1RD_0LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_06 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1LE_0LE0RF_1RC0LC_1RE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1RE_0RE0LF_1LC0RC_1LE1LA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RF1LD_0LE1LD_1LC0LG_1RA0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF1RD_0RE1RD_1RC0RG_1LA0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0RB_1LE1RF_0LB1RF_0RA1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE0LB_1RE1LF_0RB1LF_0LA1RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA1LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LA0RD_0RA1RE_1LB0RC_0LE1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RA0LD_0LA1LE_1RB0LC_0RE1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_11 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RF0RD_1LE1RD_---1LB_1RA1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0LF0LD_1RE1LD_---1RB_1LA1LF_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LB1LG_0LF---_1RA1RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RB1RG_0RF---_1LA1LG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_13 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LD1LC_1RE0LB_---1RF_1LA1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_1RD1RC_1LE0RB_---1LF_1RA1LE_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RG0RD_1LC1LE_1LF0RD_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LG0LD_1RC1RE_1RF0LD_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_15 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RG0RD_1LC1LE_1LF1LD_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LG0LD_1RC1RE_1RF1RD_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_16 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LC1LD_1RE1RF_1RC0LB_---0RA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RC1RD_1LE1LF_1LC0RB_---0LA_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6743_17 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LA0LB_0RF1LD_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1RA0RB_0LF1RD_1LD0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_18 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RG1RD_1LC1LE_1LF0RD_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0LG1LD_1RC1RE_1RF0LD_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_19 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LA1RD_1LE0LD_1LA---_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RA1LD_1RE0RD_1RA---_1RF0LB_0RG1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_20 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_1RA0LE_1LD0LF_0LG0LD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_1LA0RE_1RD0RF_0RG0RD_1RB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6743_21 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0RE_1LD1LB_1RB1RF_1RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0LE_1RD1RB_1LB1LF_1LA1LB_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_22 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LC1LD_1RA1RB_---0RF_0RC0LC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RC1RD_1LA1LB_---0LF_0LC0RC_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6743_23 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LA_1RA0LE_0RF0LE_0LC1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0RA_1LA0RE_0LF0RE_0RC1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6743_24 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_0LE1LD_1RA0LF_1RE1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_0RE1RD_1LA0RF_1LE1RA_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
