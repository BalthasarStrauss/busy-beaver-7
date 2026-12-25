(* CTL7D_828.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 828) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_00 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE0LG_1LF0LB_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE0RG_1RF0RB_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_01 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF0LB_1LA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF0RB_1RA0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_02 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF0LB_1RA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF0RB_1LA0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_03 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1LA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1RA0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_04 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1LA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1RA1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_05 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LG_0RE1LA_1LC1RG_---0LC_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RG_0LE1RA_1RC1LG_---0RC_0LE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_06 : ~halts (TM_from_str "1RB1LA_0RC1LG_0LD0RG_1RE1RA_1RF---_0LA0RD_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_0RD0LG_1LE1LA_1LF---_0RA0LD_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_07 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0LD_0RE1LG_1LF1RD_1RF1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0RD_0LE1RG_1RF1LD_1LF1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_08 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0LF_0LE1LA_1LC1RF_0RE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0RF_0RE1RA_1RC1LF_0LE1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_09 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0RD_1RE0LG_0RF1RC_1LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0LD_1LE0RG_0LF1LC_1RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_10 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LD_0RE0LE_1LF0LA_0LB---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RD_0LE0RE_1RF0RA_0RB---_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_11 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LD_0RE0LE_1LF0LA_0LB---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RD_0LE0RE_1RF0RA_0RB---_1RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_12 : ~halts (TM_from_str "1RB1LA_0RC1RA_1RD0LE_1RE0LA_1LF0LG_1LC0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LA_1LD0RE_1LE0RA_1RF0RG_1RC0RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_13 : ~halts (TM_from_str "1RB1LA_0RC1RA_1RD0LE_1RE0LA_1LF1LG_1LC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LA_1LD0RE_1LE0RA_1RF1RG_1RC0RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_14 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RD_1RE1LF_1RC0LG_0LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LD_1LE1RF_1LC0RG_0RA1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_15 : ~halts (TM_from_str "1RB1LA_0RC1RB_0RD1RC_1LD1LE_0LA0LF_---0LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0LD1LC_1RD1RE_0RA0RF_---0RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_16 : ~halts (TM_from_str "1RB1LA_0RC1RB_0RD1RG_1LE---_1LD1LF_0LA1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0LD1LG_1RE---_1RD1RF_0RA1LG_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_17 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE0RA_1LG0LF_1LD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE0LA_1RG0RF_1RD1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_18 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE0RA_1LG0LF_1LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE0LA_1RG0RF_1RD1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_19 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE0RD_1LG0LF_1LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE0LD_1RG0RF_1RD0RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_20 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE0RD_1LG0LF_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE0LD_1RG0RF_1RD0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_21 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE0RD_1LG0LF_1LD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE0LD_1RG0RF_1RD1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE0RD_1LG0LF_1LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE0LD_1RG0RF_1RD1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE1LA_0LG0LF_1LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE1RA_0RG0RF_1RD0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_828_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE1LA_0LG0LF_1LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE1RA_0RG0RF_1RD0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
