(* CTL7D_5810.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5810) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RA1LD_1RA1LG_0LC0LF_0RC1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LA1RD_1LA1RG_0RC0RF_0LC1RC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LE1LA_1RE1RA_0RA1LF_---0LG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RE1RA_1LE1LA_0LA1RF_---0RG_0RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_1RD1RA_0RF1LF_0LG0RD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_1LD1LA_0LF1RF_0RG0LD_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LF0LD_0LE---_0RB0LF_1RE1LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RF0RD_0RE---_0LB0RF_1LE1RE_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1LG0LA_1RF0RE_0RF1LB_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LC_1RG0RA_1LF0LE_0LF1RB_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_05 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RA_---0LA_0RE1LF_0LA0LB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD1LA_---0RA_0LE1RF_0RA0RB_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1LF_0RD1LA_1LC---_0RB0LG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1RF_0LD1RA_1RC---_0LB0RG_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD---_1LE1LD_1LF1RE_0RB0LG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD---_1RE1RD_1RF1LE_0LB0RG_0LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_0RB0LE_0LA0LC_0RB0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LF_0LB0RE_0RA0RC_0LB0LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LA_1RA1LC_1LF0RD_0LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RA_1LA1RC_1RF0LD_0RG0RA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RF_---1LA_1LF0LG_0RC1RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LF_---1RA_1RF0RG_0LC1LA_1RE1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RF_0RB0LE_0LA0LC_0RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LF_0LB0RE_0RA0RC_0LB1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RF_1RF1LE_0RC1LC_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LF_1LF1RE_0LC1RC_1LA0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_1LA---_0LE1RB_1LF0RB_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_1RA---_0RE1LB_1RF0LB_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_14 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD---_1RE0LD_1LF0RA_0LG0LF_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD---_1LE0RD_1RF0LA_0RG0RF_0LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_1RE1LD_---0LF_0RB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LD_1LE1RD_---0RF_0LB1RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LB_1RE1RD_1LA1RD_0RB1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RB_1LE1LD_1RA1LD_0LB1RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_17 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RG_1LE0LD_0RF1LC_1LA0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LG_1RE0RD_0LF1RC_1RA0LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_18 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RE0RD_1RG1RE_1LF1RD_1RA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LE0LD_1LG1LE_1RF1LD_1LA1RB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_19 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RE0LD_1LC0LF_1LG1RA_1RE0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LE0RD_1RC0RF_1RG1LA_1LE0LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_20 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LB_1LE1RF_0RA---_1LG0LF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RB_1RE1LF_0LA---_1RG0RF_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB0RG_1LE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_1LB0LG_1RE0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1RF_1RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1LF_1LB1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_23 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RF_0RD0LG_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LF_0LD0RG_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5810_24 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0LC0LG_0LE0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LB1RE_0RC0RG_0RE0LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
