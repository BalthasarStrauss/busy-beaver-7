(* CTL7D_623.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 623) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_00 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1LG0RE_0RC1LF_1LE1RD_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1RG0LE_0LC1RF_1RE1LD_0RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1RE0LD_0LF0RG_1LD1LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1LE0RD_0RF0LG_1RD1RF_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_02 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RF_1RA0LE_1LD0LD_1LE1RG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LF_1LA0RE_1RD0RD_1RE1LG_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD---_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD---_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_04 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE1RD_0LF0LE_1LG0RA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LF_1RE1LD_0RF0RE_1RG0LA_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_05 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RA_1LD1LE_0LG1RF_1LG0RE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD1LA_1RD1RE_0RG1LF_1RG0LE_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_06 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LD---_1RF0LE_1RF1LD_1RA0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1RD---_1LF0RE_1LF1RD_1LA0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_07 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_08 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_09 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_10 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LD1RG_1LE1LD_0RF1RB_0RA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_0RD1LG_1RE1RD_0LF1LB_0LA1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_11 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RG_1RF0LE_1RD0LD_1LB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LG_1LF0RE_1LD0RD_1RB0LC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_12 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD---_1LE1RA_1LF0LE_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD---_1RE1LA_1RF0RE_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_13 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0RF_1LA1LE_---0LD_1LG1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0LF_1RA1RE_---0RD_1RG1LF_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_14 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD0RA_1LE0LD_1RF0LD_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1LD0LA_1RE0RD_1LF0RD_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_15 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD0RG_1LE0LD_1RF0LD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1LD0LG_1RE0RD_1LF0RD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_16 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD1LC_1RE1LF_1LB0RG_0LB1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1LD1RC_1LE1RF_1RB0LG_0RB1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_17 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LA---_1RE0LE_1RF1LB_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0RA---_1LE0RE_1LF1RB_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_18 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD0RC_1RB1LE_1LB0LF_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0RD0LC_1LB1RE_1RB0RF_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_19 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB1RE_1LB0LB_0RA0RF_0RG---_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RB1LE_1RB0RB_0LA0LF_0LG---_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_20 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0LB_1RE0LC_0RA0RF_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD0RB_1LE0RC_0LA0LF_0RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_21 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0LC_1RE1LB_1LD1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD0RC_1LE1RB_1RD1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_22 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0LC_1RE1LB_1RC1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD0RC_1LE1RB_1LC1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_23 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0RG_1RA0LE_1RD1LF_1LD1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD0LG_1LA0RE_1LD1RF_1RD1RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_623_24 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD1RE_1RA0LC_0LF0RG_1LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD1LE_1LA0RC_0RF0LG_1RC1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
