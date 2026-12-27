(* CTL7D_5771.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5771) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_00 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD0RB_0LG1LE_1LA0LF_1LA---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD0LB_0RG1RE_1RA0RF_1RA---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1LF_1RA0LE_---1LF_0RG0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD1RF_1LA0RE_---1RF_0LG0RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD1RC_0LF1LE_1RC1LA_1LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD1LC_0RF1RE_1LC1RA_1RG0LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_03 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1LA_1LE0RC_0LF0RA_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1RA_1RE0LC_0RF0LA_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_04 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0LA_1LE---_1LA1LF_1LB1LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0RA_1RE---_1RA1RF_1RB1RG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_05 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_1LE0RC_0LF0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD1LB_1RE0LC_0RF0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_06 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE1RC_---1LF_1LA1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE1LC_---1RF_1RA1LG_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RA0LB_1LF0RE_0LC0LD_---1LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LA0RB_1RF0LE_0RC0RD_---1RG_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1RA_1LG0LE_0RB1LA_1RG---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF1LA_1RG0RE_0LB1RA_1LG---_1RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RD_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1LD_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD0LC_1LE0LG_1LA0RB_1RB1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD0RC_1RE0RG_1RA0LB_1LB1LF_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_11 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RC0RD_---1RE_1LF0RE_1LG1LA_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1LC0LD_---1LE_1RF0LE_1RG1RA_0RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_0LF1LC_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LB1RE_0RF1RC_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LB_0LD1RA_1LE0RF_0RG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RB_0RD1LA_1RE0LF_0LG0LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RG_1LA0LD_0RF---_0LB0RA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LG_1RA0RD_0LF---_0RB0LA_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_15 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA1RB_0RF1LE_1LD0LD_0RC1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0RA1LB_0LF1RE_1RD0RD_0LC1LF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_16 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LD1RB_0RF0RB_0LC---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LE_0RD1LB_0LF0LB_0RC---_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_17 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_1LE0RB_0LD0LF_0LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LE_1RE0LB_0RD0RF_0RA0LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RA_1LF0LG_0RG0LE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LA_1RF0RG_0LG0RE_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF0LB_0RG0LE_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF0RB_0LG0RE_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF1LD_0RG0LE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF1RD_0LG0RE_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_21 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LG_1LA1RC_1LF1LD_0RF0LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RG_1RA1LC_1RF1RD_0LF0RA_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_22 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RB_0LD0RA_1LF---_0LG0LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LB_0RD0LA_1RF---_0RG0RA_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_23 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0LE_0LD0RA_0LA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA0RE_0RD0LA_0RA1RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5771_24 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
