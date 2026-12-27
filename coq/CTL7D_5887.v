(* CTL7D_5887.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5887) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5887_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RE_0RE1RE_1LA0LE_0RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LE_0LE1LE_1RA0RE_0LG---_1RB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_1LA0LE_0RB0LD_0LE---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LG_1RA0RE_0LB0RD_0RE---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LD1LA_0LE1RA_0RC0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RD1RA_0RE1LA_0LC0LG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_1RA0LA_0RB1LA_1RD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_1LA0RA_0LB1RA_1LD0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_1LE0RA_0LF0RC_0RB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RD_1RE0LA_0RF0LC_0LB0RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_0LF1LE_1LF1LD_0RB0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LG_0RF1RE_1RF1RD_0LB0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_1RD1LA_0RB1LG_---0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LF_1LD1RA_0LB1RG_---0LB_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RG_---1LA_0LF0LB_0RG0LC_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LG_---1RA_0RF0RB_0LG0RC_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_1LA0RB_0RE1LC_1RD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_1RA0LB_0LE1RC_1LD1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LE1LD_0RB1LA_1RF1RG_0RD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RE1RD_0LB1RA_1LF1LG_0LD0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_10 : ~halts (TM_from_str "1RB0LF_0LC1RF_---1RD_0RE1LB_1LE1LA_0RD0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_---1LD_0LE1RB_1RE1RA_0LD0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_0LE1RA_0RG0LF_1LE1LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_0RE1LA_0LG0RF_1RE1RG_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_12 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1RC_1LE0LA_---1LA_0RG1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD1LC_1RE0RA_---1RA_0LG1RF_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RG---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE0LE_0LF0RC_0LG---_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_14 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD---_0RB0LG_0LE1RA_0RD0RF_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD---_0LB0RG_0RE1LA_0LD0LF_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_15 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD0RG_1RE---_1LA1RG_0LA0LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0RD0LG_1LE---_1RA1LG_0RA0RE_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_16 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0RF_1LE---_0LE1RA_1LF0RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD0LF_1RE---_0RE1LA_1RF0LB_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_17 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE1LE_0RB0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE1RE_0LB0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1LG_1RD0LF_0LC0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA1RG_1LD0RF_0RC0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1RC_1RE1LD_1LG1RA_0RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1LC_1LE1RD_1RG1LA_0LA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_1RC1RD_0RC1LC_0LG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_1LC1LD_0LC1RC_0RG0RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1RD_0RG1RC_0RB0LF_0LA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1LD_0LG1LC_0LB0RF_0RA0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD0LD_0RD1LA_1RA1RA_0RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD0RD_0LD1RA_1LA1LA_0LB1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE0LD_0RD1LA_1RA0RC_0RF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE0RD_0LD1RA_1LA0LC_0LF1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5887_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1LA---_1RB0LC_0LC1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_1RA---_1LB0RC_0RC1RF_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
