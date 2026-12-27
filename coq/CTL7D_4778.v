(* CTL7D_4778.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4778) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_---1LA_0RE1LC_1LB1RE_1LG1RB_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_---1RA_0LE1RC_1RB1LE_1RG1LB_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RB_1LE---_0LA0LD_1LG0RA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LB_1RE---_0RA0RD_1RG0LA_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_02 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD0LA_0LE1RG_1LA1LE_1LB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD0RA_0RE1LG_1RA1RE_1RB1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_03 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RB_1LB0LG_1LC0LA_---0RE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LB_1RB0RG_1RC0RA_---0LE_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_04 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_0LE---_1RF1LF_1RB1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_0RE---_1LF1RF_1LB1RC_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4778_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC0LD_0RA1LE_0LA1LF_0LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC0RD_0LA1RE_0RA1RF_0RA0LG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_06 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD0RE_0LE1RF_1LA---_0LB1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0LD0LE_0RE1LF_1RA---_0RB1RG_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4778_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LC_1RE1RE_0RF---_1RG0LD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0RC_1LE1LE_0LF---_1LG0RD_1RC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_08 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RA1RD_1LE1RF_1LA0LF_0LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1LA1LD_1RE1LF_1RA0RF_0RE0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LG0LD_0LE1RG_1RE1LF_---0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RG0RD_0RE1LG_1LE1RF_---0LB_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD1LA_1RA0LE_1LA0RE_1LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RD1RA_1LA0RE_1RA0LE_1RC1RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LB_0LE0LF_1RC---_1RE1RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RB_0RE0RF_1LC---_1LE1LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4778_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1RE0LA_1LA1RD_---0RE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RC_1LE0RA_1RA1LD_---0LE_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RE0LD_1LC0LC_1RA1LE_1RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LE0RD_1RC0RC_1LA1RE_1LE1LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LF1LD_1RE0LC_---1RD_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RF1RD_1LE0RC_---1LD_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_15 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB1LD_0RE1LF_1LF1RE_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB1RD_0LE1RF_1RF1LE_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_16 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RB1LD_1LE0RA_1LA0LC_0LG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LB1RD_1RE0LA_1RA0RC_0RG1LA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_17 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE0LA_1LF0RA_1RA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE0RA_1RF0LA_1LA1RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_18 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LE1RF_1LB0LB_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LB_1RE1LF_1RB0RB_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_19 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD0RA_---0LE_1LB1LF_1LA0LC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1RD0LA_---0RE_1RB1RF_1RA0RC_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RA_1LA1LE_1LG1LC_1LA1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LA_1RA1RE_1RG1RC_1RA1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_21 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RF_1LE0RB_0RF1LD_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LF_1RE0LB_0LF1RD_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LE_0RA0LE_1LF1RE_1RD1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0RE_0LA0RE_1RF1LE_1LD1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4778_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RB_1LE0LG_1LA0LE_1LG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1LD0LB_1RE0RG_1RA0RE_1RG0RC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4778_24 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_0RE1RD_1LF0RA_1LG0LB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD---_0LE1LD_1RF0LA_1RG0RB_1LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
