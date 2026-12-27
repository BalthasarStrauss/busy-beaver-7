(* CTL7D_4790.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4790) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4790_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_0RA1RD_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_0LA1LD_1LB1RG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1RE0LF_1LE1RC_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1LE0RF_1RE1LC_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1RE1RE_0LE0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1LE1LE_0RE0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0RD_0LE1LD_0LF0RD_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0LD_0RE1RD_0RF0LD_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LF1LD_0LE---_0RB1LB_1LA0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RF1RD_0RE---_0LB1RB_1RA0RE_1LB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA1LD_0RA1RE_1RC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA1RD_0LA1LE_1LC0RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4790_06 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RA1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LG_1RE0LB_1LA1RE_1LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD0RG_1LE0RB_1RA1LE_1RG0RA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1LG0LE_1LF0LE_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1RG0RE_1RF0RE_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1RC0LE_1LF0LE_0LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1LC0RE_1RF0RE_0RC0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RE_0LA1LD_1LE0RD_1RD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LE_0RA1RD_1RE0LD_1LD0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_11 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RF1LD_1LA1RD_0LB1LB_1RC---_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_0LF1RD_1RA1LD_0RB1RB_1LC---_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_12 : ~halts (TM_from_str "1RB1LG_0LC1LC_1RA1RD_1LE0RC_---0LF_0LG0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RC_1LA1LD_1RE0LC_---0RF_0RG0RG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RA_0LE1RA_0LF1LE_0LG0LA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LA_0RE1LA_0RF1RE_0RG0RA_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_14 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_0LE1RF_1RF1LA_1LA0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_0RE1LF_1LF1RA_1RA0LA_1RC0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_15 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1RE1RG_1LF0LG_1LD1LF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_1LE1LG_1RF0RG_1RD1RF_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_16 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_1LE0LC_0LA0LB_1LC0RG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_1RE0RC_0RA0RB_1RC0LG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4790_17 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD0LF_0LE1RB_---1LF_1LA0LE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0RD0RF_0RE1LB_---1RF_1RA0RE_1LD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_18 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_1LE0LE_0LA1LD_0RD1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LF_1RE0RE_0RA1RD_0LD1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_19 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RC_0LE0RC_---1LF_0LA0LB_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA1LC_0RE0LC_---1RF_0RA0RB_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4790_20 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0RC_1LE1RC_0LG0LF_1LC1LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LD0LC_1RE1LC_0RG0RF_1RC1RA_1LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_21 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LF0RD_1LC1RE_1LE1RC_1LA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RF0LD_1RC1LE_1RE1LC_1RA1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4790_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_0RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_0LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4790_23 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LF1RD_---1LA_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RF1LD_---1RA_1LG0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4790_24 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
