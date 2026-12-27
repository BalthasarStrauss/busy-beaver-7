(* CTL7D_3914.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3914) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC1RB_0LF---_1LA1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_0RC1LB_0RF---_1RA1LG_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RG0LD_1RE1LD_0LD0RF_1LC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LG0RD_1LE1RD_0RD0LF_1RC1RF_---1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_02 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA1LD_0LB1LE_1LB0RF_0LD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA1RD_0RB1RE_1RB0LF_0RD1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_03 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA1LD_0RE0LF_0RG0LB_1LD1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA1RD_0LE0RF_0LG0RB_1RD1RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RG_1RD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LG_1LD0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_1RE0LC_0RG0LF_1RA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RD_1LE0RC_0LG0RF_1LA1LA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3914_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE0RD_1RG0LC_1LA1LE_0LD1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RE0LD_1LG0RC_1RA1RE_0RD1LF_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_07 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA1LD_1RA0LE_0RF0LB_0LA---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA1RD_1LA0RE_0LF0RB_0RA---_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_08 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_1LC1RE_1LE1LF_1LG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_1RC1LE_1RE1RF_1RG0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_0LE0LG_1RC1RB_1RC---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_0RE0RG_1LC1LB_1LC---_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_10 : ~halts (TM_from_str "1RB0RC_1RC---_1LC0RD_0LE1LD_1RG1LF_1RD0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RC0LD_0RE1RD_1LG1RF_1LD0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_11 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_12 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_13 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1RE1RA_0LF---_1LC1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD1RG_1LE1LA_0RF---_1RC1RB_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_14 : ~halts (TM_from_str "1RB0RC_1RC0RF_0LD0LE_0LA1LD_---0RA_1RC1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_0RD0RE_0RA1RD_---0LA_1LC1RG_0RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_15 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD0RB_1LE1LD_0LF0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RB_1RD0LB_1RE1RD_0RF0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_16 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1RD_0LE0RE_1RA1LB_---1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_1LD1LD_0RE0LE_1LA1RB_---1RG_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_17 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1RB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1LB0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_18 : ~halts (TM_from_str "1RB0RD_0LB1RC_1RD0RA_1LE0LC_---0LF_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1LC_1LD0LA_1RE0RC_---0RF_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_19 : ~halts (TM_from_str "1RB0RD_0LC0LD_---1LD_1RE0LE_1RF1LB_1LG0LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RD_---1RD_1LE0RE_1LF1RB_1RG0RA_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3914_20 : ~halts (TM_from_str "1RB0RD_0LC1RA_0LD1LA_1LF0RE_1LB1RA_1RG0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_0RD1RA_1RF0LE_1RB1LA_1LG0RG_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_21 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LG_1LE1RA_0LA0LF_0LG0LF_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RG_1RE1LA_0RA0RF_0RG0RF_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_22 : ~halts (TM_from_str "1RB0RD_0RC0LB_0RD1RF_0LE1RA_1LF1LD_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RB_0LD1LF_0RE1LA_1RF1RD_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_23 : ~halts (TM_from_str "1RB0RD_0RC0LF_0RD1RA_0LE1RA_1LF1LG_0LB0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_0LD1LA_0RE1LA_1RF1RG_0RB0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3914_24 : ~halts (TM_from_str "1RB0RD_0RC0RF_0LD0RA_1LA0LE_1LD1LG_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_0RD0LA_1RA0RE_1RD1RG_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
