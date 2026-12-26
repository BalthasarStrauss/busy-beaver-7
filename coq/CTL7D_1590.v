(* CTL7D_1590.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1590) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LB1RD_1RE1RG_0LF1LC_0RB1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RB1LD_1LE1LG_0RF1RC_0LB1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LC1RD_0RF0LB_1LB0RC_1RG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RC1LD_0LF0RB_1RB0LC_1LG0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RG_0LA---_0LF1LC_1RA1LB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LG_0RA---_0RF1RC_1LA1RB_1LF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RE_1LB0RB_1LF0RD_1LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1LE_1RB0LB_1RF0LD_1RD1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD0RD_0LA1RA_1LF0LB_1RD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1LD0LD_0RA1LA_1RF0RB_1LD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1RD1LC_0LA0RC_1LF0LG_1LB1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1LD1RC_0RA0LC_1RF0RG_1RB1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_06 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD1LC_1RE1RB_1LB---_1LG0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD1RC_1LE1LB_1RB---_1RG0RD_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_07 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD1RB_1RE1LB_1LB---_1LG0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD1LB_1LE1RB_1RB---_1RG0RD_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0LA_1LA0RC_1LB1LE_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD0RA_1RA0LC_1RB1RE_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_09 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0LE_1LE0LC_1RG1LF_1LC0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD0RE_1RE0RC_1LG1RF_1RC0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0RB_1LA1LF_1LD0RF_1LG0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD0LB_1RA1RF_1RD0LF_1RG0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_11 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1LA_1LA1RG_0LB0RF_1LE1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD1RA_1RA1LG_0RB0LF_1RE1LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_12 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1LC_1LA0RC_1LB1LE_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD1RC_1RA0LC_1RB1RE_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1LC_1LE0RC_1LB1LE_1LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD1RC_1RE0LC_1RB1RE_1RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_14 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD1LE_0LE0RA_1RG1LF_1LB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1LD1RE_0RE0LA_1LG1RF_1RB0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_15 : ~halts (TM_from_str "1RB1RE_0RC0LG_0LD1RF_0LE---_1LB0RD_1RA0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_0RD1LF_0RE---_1RB0LD_1LA0RF_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_16 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0LA_1LE1LB_1LF---_1LB0LC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_0LD0RA_1RE1RB_1RF---_1RB0RC_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_17 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD---_1RA1RE_1LF0RG_0RD0LD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD---_1LA1LE_1RF0LG_0LD0RD_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_18 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD0LD_0RA0LA_1LF0RD_0LB1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD0RD_0LA0RA_1RF0LD_0RB1RC_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_19 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0LF_1LA0LF_0RF0LE_1LD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD0RF_1RA0RF_0LF0RE_1RD1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_20 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1RC_1LE0LD_1RF0LC_---0RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1LC_1RE0RD_1LF0RC_---0LG_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1590_21 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD1RG_1LE0RA_0LF0LE_1LA0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1LD1LG_1RE0LA_0RF0RE_1RA0RC_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_22 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD0RG_0LA1LF_1LE0LF_1LD---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_0RD0LG_0RA1RF_1RE0RF_1RD---_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_23 : ~halts (TM_from_str "1RB1RE_0RC0RD_0LD1RB_1LE---_1RF0LE_1LG1RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0RD1LB_1RE---_1LF0RE_1RG1LA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1590_24 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD1LE_1LE0RA_0LF---_1LG0LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_0LD1RE_1RE0LA_0RF---_1RG0RE_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
