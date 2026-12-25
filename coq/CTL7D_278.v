(* CTL7D_278.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 278) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_1RD0LA_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_1LD0RA_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RD_1LA1LE_1RD0LA_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LD_1RA1RE_1LD0RA_1LA1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC1RA_1RD0LE_1LA1LC_1RF0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC1LA_1LD0RE_1RA1RC_1LF0LG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RB_1LE0LG_1LA1LE_0RA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LB_1RE0RG_1RA1RE_0LA0LA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RB_1LE1LG_1LA0LE_0RA0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LB_1RE1RG_1RA0RE_0LA0LA_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RB_1LE1LG_1LA1LE_0RA0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LB_1RE1RG_1RA1RE_0LA0LA_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_1RE0LA_0LE1LD_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LA_1LE0RA_0RE1RD_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_0RD---_1RE1LD_1LA1RF_1RA0LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_0LD---_1LE1RD_1RA1LF_1LA0RF_1LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_0LE1LA_1RC0LF_0RB---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_0RE1RA_1LC0RF_0LB---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE0RD_0RE1LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE0LD_0LE1RF_1RA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE0RD_1LA0LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE0LD_1RA0RF_1RA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE0RD_1LA1LF_1RA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE0LD_1RA1RF_1LA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_0RE0LF_1RC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_0LE0RF_1LC---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_13 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_1LA0LF_1LA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_1RA0RF_1RA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_14 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_1LA0LF_1RC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_1RA0RF_1LC---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_15 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LA_1LA1LF_1RA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RA_1RA1RF_1LA---_0LA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_16 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LC_1RA1LE_1RF0LC_---0RD_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1RC_1LA1RE_1LF0RC_---0LD_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_17 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LC_1RA1LE_1RF0LC_---0RD_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1RC_1LA1RE_1LF0RC_---0LD_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_18 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LC_1RA1LE_1RF0LC_---0RD_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1RC_1LA1RE_1LF0RC_---0LD_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_19 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0RE0LA_0LC0LF_1RC1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LA_0LE0RA_0RC0RF_1LC1LA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_20 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RE_1LC1LF_---0LF_1LF1LA_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LE_1RC1RF_---0RF_1RF1RA_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_21 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RF_1LE1RG_0LF0LD_1RF0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LF_1RE1LG_0RF0RD_1LF0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_22 : ~halts (TM_from_str "1RB0LD_0RC1LB_0LD0RA_1LE1RG_0LA1LF_1LD0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_0RD0LA_1RE1LG_0RA1RF_1RD0LB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_23 : ~halts (TM_from_str "1RB0LD_0RC1LB_0LD0RA_1LE1RG_0LA1LF_1LD0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_0RD0LA_1RE1LG_0RA1RF_1RD0LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_278_24 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0LA_1RE0LG_---1RF_1RC0RA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD0RA_1LE0RG_---1LF_1LC0LA_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
