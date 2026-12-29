(* CTL7D_6166.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6166) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0RG_1LE1LF_0RB0LD_0LD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD0LG_1RE1RF_0LB0RD_0RD0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_01 : ~halts (TM_from_str "1RB0RC_0RC0LA_1RD---_1RE1RD_1LF0LG_0RA1LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1LD---_1LE1LD_1RF0RG_0LA1RG_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LG_0RF1LB_1RA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RG_0LF1RB_1LA1RF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_03 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE1LG_1LB1RE_1LD0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RC0RA_0LE1RG_1RB1LE_1RD0RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6166_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1LD_1LE---_1LA1RF_0RG0LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RF1RD_1RE---_1RA1LF_0LG0RF_1RB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_05 : ~halts (TM_from_str "1RB0RE_0RC0LG_0RD---_1RE0LG_1LF0RF_0LD1RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_0LD---_1LE0RG_1RF0LF_0RD1LA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_06 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD---_1LE0RD_0RA0LB_1RD0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1LD---_1RE0LD_0LA0RB_1LD0RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RB0LE_1LF1LG_0RE1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LB0RE_1RF1RG_0LE1RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_08 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_0RB1RC_1LG1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_0LB1LC_1RG1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_09 : ~halts (TM_from_str "1RB0RF_0RC1LC_0RD1LA_1LE0RF_0LE1RA_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_0LD1RA_1RE0LF_0RE1LA_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_10 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1LA0LC_0LF1RA_0RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_1RA0RC_0RF1LA_0LA0LG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_11 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0RD_---0RE_1LF0LB_0RG1LD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0LD_---0LE_1RF0RB_0LG1RD_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD1RD_1RE1RC_1LF1LE_0RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD1LD_1LE1LC_1RF1RE_0LA0RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6166_13 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD0RE_0LG0LE_1LG0LF_1LD---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD0LE_0RG0RE_1RG0RF_1RD---_0LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_14 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RD_1LE1RF_0LA0LB_1RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0LD_1RE1LF_0RA0RB_1LC1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_15 : ~halts (TM_from_str "1RB1LB_1RC0RB_0RD1LA_0RE0LF_1LC---_1LF0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0LD1RA_0LE0RF_1RC---_1RF0RG_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_16 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LD0LF_1LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RA0RE_1RD0RF_1RG0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6166_17 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD1LG_1LE0RF_0LE1RF_1RC---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD1RG_1RE0LF_0RE1LF_1LC---_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_18 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RF0LF_0RG0LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_1RE1LB_0LF0RF_0LG0RE_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_19 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE0RG_0RB0LF_0RE0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RB_1RE0LG_0LB0RF_0LE0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6166_20 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RE1RA_---1LC_1LB0RF_1RE1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_0LE1LA_---1RC_1RB0LF_1LE1LF_0RA0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_21 : ~halts (TM_from_str "1RB1LD_1LC0RF_---1RA_0LG0LE_1LA1LE_1RC1LD_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---1LA_0RG0RE_1RA1RE_1LC1RD_0LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1LA_1LB0LE_0LF1RA_0LG---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0LD1RA_1RB0RE_0RF1LA_0RG---_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_23 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD1LD_1RE1RD_1LF1RB_---1LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_0RD1RD_1LE1LD_1RF1LB_---1RG_0RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6166_24 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC1RA_0LG0LF_1RE0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1RD1RA_0RC1LA_0RG0RF_1LE0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
