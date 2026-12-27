(* CTL7D_5085.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5085) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LB1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RB1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_0RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_0LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_1RE---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_1LE---_1LA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LB1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RB1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LF1RD_---0RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RF1LD_---0LA_1LB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LA_1LE0RF_1LA0LD_1LD0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RA_1RE0LF_1RA0RD_1RD0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_08 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_09 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---0RF_1RA0LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---0LF_1LA0RF_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_12 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---0RF_1RA0LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---0LF_1LA0RF_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_13 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LD0LC_1LA1RE_1RF1RD_1RA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RD0RC_1RA1LE_1LF1LD_1LA1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE1LD_1LC0RF_1LA0LC_1RC1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE1RD_1RC0LF_1RA0RC_1LC1LB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RE1RF_1LF1RE_0LC1LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_1LE1LF_1RF1LE_0RC1RA_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_16 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1RE0RC_1RA0LF_0RA0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1LE0LC_1LA0RF_0LA0RG_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_17 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1RE1RE_1RA0LF_0RA0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1LE1LE_1LA0RF_0LA0RG_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5085_18 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0LE0LE_1LA1LB_1RA1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0RE0RE_1RA1RB_1LA1LB_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB0RD_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_20 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB1RF_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_22 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_1LB1RD_1RB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_1RB1LD_1LB1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_23 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_1LB1RD_1RB1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_1RB1LD_1LB1RF_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5085_24 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_1LF1RD_1RB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_1RF1LD_1LB1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
