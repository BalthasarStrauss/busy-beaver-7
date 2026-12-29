(* CTL7D_6173.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6173) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0LE0RE_1RF---_1LG0LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0RE0LE_1LF---_1RG0RA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF0RG_1LG0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF0LG_1RG0RA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_02 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_03 : ~halts (TM_from_str "1RB1RB_1LB1LC_1LD0RE_1RA0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RB1RC_1RD0LE_1LA0RF_1RB1LC_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_0RA0LD_1LE1LE_1RB0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_0LA0RD_1RE1RE_1LB0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_05 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LF_1RA0LC_0LE0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RF_1LA0RC_0RE0RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_06 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD1RF_1LE0LD_0RF1LB_0LA0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD1LF_1RE0RD_0LF1RB_0RA0LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_07 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LF1LD_1RE1RG_1LB1RA_0LC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RF1RD_1LE1LG_1RB1LA_0RC1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_08 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LD1RE_0RG1LF_0RB0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RD1LE_0LG1RF_0LB0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_09 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LC1LA_0RC0RE_---0RF_0RD0LG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RC1RA_0LC0LE_---0LF_0LD0RG_1RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_1LE0LG_0RE1LB_0LE1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD1LA_1RE0RG_0LE1RB_0RE1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_11 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RF_1LD1LA_0RB0RE_0LG1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LF_1RD1RA_0LB0LE_0RG1LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_12 : ~halts (TM_from_str "1RB1RF_0LC1RA_---1LD_1LE0LD_0RA1LG_1RG0LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LA_---1RD_1RE0RD_0LA1RG_1LG0RB_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LC0LD_0LE0LA_0RF0RB_1RG---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RC0RD_0RE0RA_0LF0LB_1LG---_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_1LE1LF_1RA1LB_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_1RE1RF_1LA1RB_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RG0LD_1LE1LF_1RA1LB_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LG0RD_1RE1RF_1LA1RB_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_16 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1RC_1LE1LC_---0LF_1RC1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD1LC_1RE1RC_---0RF_1LC1RG_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6173_17 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LB1RB_1RA1RE_1RF---_1LG1RD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RB1LB_1LA1LE_1LF---_1RG1LD_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
