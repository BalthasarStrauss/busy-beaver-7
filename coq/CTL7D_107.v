(* CTL7D_107.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 107) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LE0LD_1RE0LA_1RF1LG_1LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0RE0RD_1LE0RA_1LF1RG_1RD1LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RD0LB_0LA1RE_0RA0RD_1RC---_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0LD0RB_0RA1LE_0LA0LD_1LC---_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE1LD_1LB0RA_1RC1RA_---1RD_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE1RD_1RB0LA_1LC1LA_---1LD_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_0LE0LG_0RF1LD_1RA0LD_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_0RE0RG_0LF1RD_1LA0RD_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_0LE0LG_0RF1LD_1RA0LD_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_0RE0RG_0LF1RD_1LA0RD_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0LE---_1RE1LB_0RG0RA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0RE---_1LE1RB_0LG0LA_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0LE---_1RE1LB_1RG0RA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0RE---_1LE1RB_1LG0LA_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE1LC_1LA---_0LG1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0LE1RC_1RA---_0RG1LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE1LC_1LA---_0LG1RD_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0LE1RC_1RA---_0RG1LD_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE1LC_1LA---_0LG1RD_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0LE1RC_1RA---_0RG1LD_0RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE1LC_1LA---_0LG1RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0LE1RC_1RA---_0RG1LD_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_107_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_0RB---_1LF0LE_1LA1RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_0LB---_1RF0RE_1RA1LG_0LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_0RB0LB_1LD0LD_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_0LB0RB_1RD0RD_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_107_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_0RB1LC_1LF0LG_1LA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_0LB1RC_1RF0RG_1RA1LD_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_107_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_0RB1LC_1LF0LG_1LA1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_0LB1RC_1RF0RG_1RA1LD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG0LD_0LE---_0RF1LC_1LA1RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG0RD_0RE---_0LF1RC_1RA1LE_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_16 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG0LD_1LE1RD_1RD0LB_1LC---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG0RD_1RE1LD_1LD0RB_1RC---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RG0LD_1LE1RD_1RD0LB_1RG---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LG0RD_1RE1LD_1LD0RB_1LG---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_107_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA1LD_1LE1LD_1RF0LG_0LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA1RD_1RE1RD_1LF0RG_0RC1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_19 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LD_0LE0LG_0RF1LC_1LA1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD0RD_0RE0RG_0LF1RC_1RA1LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_107_20 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA1RD_1LC1LE_1LD0LF_1LE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA1LD_1RC1RE_1RD0RF_1RE0RG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_21 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD1LC_0LE0LB_0RF---_1RA0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD1RC_0RE0RB_0LF---_1LA0RG_1RF0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_22 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE1LA_1RE1RD_1RA0RG_---1LB_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RE1RA_1LE1LD_1LA0LG_---1RB_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_23 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD1LC_1RF0LE_---1LF_1LG0LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD1RC_1LF0RE_---1RF_1RG0RB_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_107_24 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0LC0RG_0RA---_0LC0LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0RC0LG_0LA---_0RC0RD_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
