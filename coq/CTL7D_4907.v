(* CTL7D_4907.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4907) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_00 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD1LD_0LE0RF_1LA1RE_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD1RD_0RE0LF_1RA1LE_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_01 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RE1RD_1LF1RC_1LD0RG_0LA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LE1LD_1RF1LC_1RD0LG_0RA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_02 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_0RF1RE_0LF0RB_1LA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_1LD1RB_0LF1LE_0RF0LB_1RA0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_03 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RC1LA_1RC1RE_0LB---_1LE1RG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LC1RA_1LC1LE_0RB---_1RE1LG_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_04 : ~halts (TM_from_str "1RB0LF_1LC0LF_0LD0LC_0LE0LA_1RE1LA_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_0RD0RC_0RE0RA_1LE1RA_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_05 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LF1LD_1RE0LC_---1RD_1RG0RB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_0RF1RD_1LE0RC_---1LD_1LG0LB_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4907_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_1RE1LF_1RA---_1LA0RG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_1LE1RF_1LA---_1RA0LG_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LA1RE_0LF1RG_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1RA1LE_0RF1LG_---1RG_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RG1LD_0LE1LF_0RA0LC_1RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LG1RD_0RE1RF_0LA0RC_1LE1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4907_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_0LE1LA_0RF0LG_1RB1LD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_0RE1RA_0LF0RG_1LB1RD_1LF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF1LD_1LA0LF_1RB1LE_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LF1RD_1RA0RF_1LB1RE_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE0LA_1LA1RE_0LG1RB_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1RE0RA_1RA1LE_0RG1LB_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_0LE0LA_1RE1LA_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_0RE0RA_1LE1RA_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LB_0LE0LF_1RC---_1RE0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RB_0RE0RF_1LC---_1LE0RG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4907_15 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1LE1RA_1RF1RG_1LA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RC_1RE1LA_1LF1LG_1RA0RB_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_16 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LF1LD_1RE0LC_---1RD_1RG0RB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_0RF1RD_1LE0RC_---1LD_1LG0LB_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_17 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0RD_1RA1LE_1LC1LF_---1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0LD_1LA1RE_1RC1RF_---1RG_1LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_18 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB1LD_0RE0LE_1LF1RE_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB1RD_0LE0RE_1RF1LE_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RB0LE_1LG1LA_1LD0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LB0RE_1RG1RA_1RD0LE_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4907_20 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RB1RE_1RC---_1LG0RE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LB1LE_1LC---_1RG0LE_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_1RD0RB_---1RA_1LG1LF_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD0RC_1LD0LB_---1LA_1RG1RF_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LC0RB_0RA1RF_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RC0LB_0LA1LF_1RA1LG_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_23 : ~halts (TM_from_str "1RB0LF_1LC1RF_---0LD_1LE0RD_0LF1LE_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_---0RD_1RE0LD_0RF1RE_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4907_24 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_1RB1LE_1RA0LD_0RD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_1LB1RE_1LA0RD_0LD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
