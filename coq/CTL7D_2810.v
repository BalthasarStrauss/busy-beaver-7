(* CTL7D_2810.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2810) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2810_00 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD1RE_1LB0RA_1RF---_1RD0RG_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD1LE_1RB0LA_1LF---_1LD0LG_0LG1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_01 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1LA0RB_1RD0RF_---1RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_1RD1LE_1RA0LB_1LD0LF_---1LG_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_02 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD---_0LE0LC_1LA0RC_1RG0LC_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD---_0RE0RC_1RA0LC_1LG0RC_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_03 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE1RA_1RF1LF_0LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE1LA_1LF1RF_0RD0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_04 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD0LC_1RE0LG_1LF0RF_---1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LA_1LD0RC_1LE0RG_1RF0LF_---1RG_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LF1LD_0RE0RF_0LA0RA_0RG0LE_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_0RF1RD_0LE0LF_0RA0LA_0LG0RE_1LD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1RA_0LC---_0RG0RA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1LA_0RC---_0LG0LA_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_07 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LF1RD_0RG1RE_1LB1RC_0RD0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RF1LD_0LG1LE_1RB1LC_0LD0LE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_08 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RF0RD_1RG0LE_1RC1LE_1LB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LF0LD_1LG0RE_1LC1RE_1RB0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_09 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_1RE0LA_1RF0LC_1LD1RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_---0RD_1LE0RA_1LF0RC_1RD1LG_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_10 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LC_1RD0RE_1LB1RE_0LG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0RC_1LD0LE_1RB1LE_0RG1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF1LD_1RA1LG_0RB0RA_---0LA_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF1RD_1LA1RG_0LB0LA_---0RA_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LC_1LD0RA_0RF1RG_1LF1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LD0RC_1RD0LA_0LF1LG_1RF1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LE1LD_0LC0RB_1LA0RB_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RE1RD_0RC0LB_1RA0LB_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD0RC_1LA0LF_0RB1RD_1LF1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD0LC_1RA0RF_0LB1LD_1RF1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_15 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_16 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_0LF0LA_1RE0RF_1RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_0RF0RA_1LE0LF_1LD1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_17 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RF_1RA0LE_1RG0LD_1RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0LF_1LA0RE_1LG0RD_1LA1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_18 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LE_1RC1LG_1RF1LA_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RE_1LC1RG_1LF1RA_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2810_19 : ~halts (TM_from_str "1RB0LC_0LA1LE_0LD1RE_1LA1LD_0RG1RF_---0RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RE_0RD1LE_1RA1RD_0LG1LF_---0LE_1LD0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_20 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1RC_1LA1LD_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1LC_1RA1RD_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_21 : ~halts (TM_from_str "1RB0LC_0LC1LC_0LG1LD_1LE0LA_0RF1LD_0RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_0RG1RD_1RE0RA_0LF1RD_0LA1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_22 : ~halts (TM_from_str "1RB0LC_0LC1LC_0LG1LD_1LE0LA_0RF1RB_0RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_0RG1RD_1RE0RA_0LF1LB_0LA1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2810_23 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_0RG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_0LG1LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2810_24 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LG1LD_0LE0RA_1RF---_0RB1RE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RG1RD_0RE0LA_1LF---_0LB1LE_1LF0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
