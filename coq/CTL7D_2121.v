(* CTL7D_2121.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2121) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0RD_1RE1LB_1LF1RA_1LG1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0LD_1LE1RB_1RF1LA_1RG1RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1LE1LB_1RA1RA_0RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1RE1RB_1LA1LA_0LD1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD1LB_1LF1LE_1RB0LD_1RA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LD1RB_1RF1RE_1LB0RD_1LA0RG_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0LD_1LE1LF_1RA1LA_1LG0LB_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---0RD_1RE1RF_1LA1RA_1RG0RB_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RG0LD_1LE0LF_1RA1LE_1LG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LG0RD_1RE0RF_1LA1RE_1RG1RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_1LE0LF_1RA1LE_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_1RE0RF_1LA1RE_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2121_06 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_---1RA_0RF1RE_1LB1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LD0RB_---1LA_0LF1LE_1RB1LG_0LC1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_07 : ~halts (TM_from_str "1RB0RE_1LC1LC_1RF0RD_1LE1LD_1LC0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1LF0LD_1RE1RD_1RC0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_08 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RF1RB_1RF1LE_1LC0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LF1LB_1LF1RE_1RC0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA1LD_0LB0LD_1RC0RF_1RC---_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LA1RD_0RB0RD_1LC0LF_1LC---_1RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LB_1RA0LB_0RD1RF_0RE0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RB_1LA0RB_0LD1LF_0LE0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF0LD_1RB0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF0RD_1LB0LG_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_1RB---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_1LB---_0LA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LG0LD_1LE1LF_1RA1LE_0RC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RG0RD_1RE1RF_1LA1RE_0LC0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2121_14 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0LC_1LE0RF_1RD0LG_---0RA_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD0RC_1RE0LF_1LD0RG_---0LA_0RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_15 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RD1RC_1LE0RA_1RF0LF_0RG0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1LD1LC_1RE0LA_1LF0RF_0LG0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_---0RD_1LF1LE_1LD1RA_1LG0LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_---0LD_1RF1RE_1RD1LA_1RG0RB_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_17 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_1RG1LE_0LF0LE_1RD1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_1LG1RE_0RF0RE_1LD1RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_18 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LF_1LG0LA_1RC1RG_1LC1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RF_1RG0RA_1LC1LG_1RC1RF_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_19 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RD_1RF1LE_1RA1RC_1LB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LD_1LF1RE_1LA1LC_1RB1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_20 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1RF_0RE1LB_1RA1RE_0LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD1LF_0LE1RB_1LA1LE_0RD1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_21 : ~halts (TM_from_str "1RB0RE_1RC0LE_0RD0RB_1LD0LA_1LB0LF_1LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_0LD0LB_1RD0RA_1RB0RF_1RG1RC_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_22 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_0RF1LE_0LC0LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_0LF1RE_0RC0RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_23 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LC_1LE1LC_1RA0RF_1RA1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RC_1RE1RC_1LA0LF_1LA1LD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2121_24 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LB1RE_1LB0RF_1LF0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RB1LE_1RB0LF_1RF0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
