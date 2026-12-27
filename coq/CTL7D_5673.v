(* CTL7D_5673.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5673) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_00 : ~halts (TM_from_str "1RB1RB_1LC1RA_1RE1LD_1LE1LF_0RB---_0LG0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1LE1RD_1RE1RF_0LB---_0RG0RC_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_01 : ~halts (TM_from_str "1RB1RC_0RC0LG_1RD---_0RE0LA_1LF0LB_1LG0LF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1LD---_0LE0RA_1RF0RB_1RG0RF_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_02 : ~halts (TM_from_str "1RB1RC_0RC1LF_1RD---_0LE0RG_0RB1LE_0LD1LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1LD---_0RE0LG_0LB1RE_0RD1RC_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_03 : ~halts (TM_from_str "1RB1RC_1LA0LF_1LD0LD_0RE0LC_---0RF_0RG1RF_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_1RD0RD_0LE0RC_---0LF_0LG1LF_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_04 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD1LF_1LE1RA_0RC0LE_1RD0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1LD1RF_1RE1LA_0LC0RE_1LD0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_05 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD1RA_0RC0LD_1LE0LF_---1LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD1LA_0LC0RD_1RE0RF_---1RG_1LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RC_1LE0LA_---0LF_1LB1LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD1LC_1RE0RA_---0RF_1RB1RG_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_07 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_1LD1LF_0RG0RD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_1RD1RF_0LG0LD_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_08 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0LF_0RB0RF_1LF0RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0RF_0LB0LF_1RF0LG_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE1LD_0RB0LE_1LG1LF_0LC---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RE1RD_0LB0RE_1RG1RF_0RC---_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_10 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LG1RA_1LE0RE_1LF0RD_1LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RG1LA_1RE0LE_1RF0LD_1RB1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE---_1LA0RB_1LG0RE_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE---_1RA0LB_1RG0LE_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_12 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE1LF_1RF1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE1RF_1LF1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RF1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LF1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA1RA_1LE1RF_0RB0LE_---1RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0RA1LA_1RE1LF_0LB0RE_---1LG_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_15 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB0RF_0RE0LB_1RC0RF_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB0LF_0LE0RB_1LC0LF_1LG0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_16 : ~halts (TM_from_str "1RB1RE_0LC0RE_0LF1LD_0RB0LF_1RA0LA_1LD0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_0RF1RD_0LB0RF_1LA0RA_1RD0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_17 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RE1LD_0RB0LF_1LC1RA_1RE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_0LE1RD_0LB0RF_1RC1LA_1LE0RG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_18 : ~halts (TM_from_str "1RB1RE_0RC1LD_1RD0RA_1LB0RG_0LF1RF_---1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1LD0LA_1RB0LG_0RF1LF_---1LC_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_19 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_0RE0LF_1RA0LG_0LB1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_0LE0RF_1LA0RG_0RB1LF_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5673_20 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RD_0RG1RA_1LB1RB_0LD1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LD_0LG1LA_1RB1LB_0RD1RE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_21 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD0RE_0LF1RA_1LE0RB_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD0LE_0RF1LA_1RE0LB_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_22 : ~halts (TM_from_str "1RB1RF_0RC0LE_0LD0RA_1LB1LG_1LB1LD_0RG---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0RD0LA_1RB1RG_1RB1RD_0LG---_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5673_23 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD---_0LD1RA_1LE1LA_0RG0RF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD---_0RD1LA_1RE1RA_0LG0LF_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5673_24 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD0RA_1LB0LG_1LC0LB_1RA1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD0LA_1RB0RG_1RC0RB_1LA1LC_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
