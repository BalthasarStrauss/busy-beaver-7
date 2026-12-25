(* CTL7D_131.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 131) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF1RG_0RA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF1LG_0LA0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_01 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF1RG_0RC0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF1LG_0LC0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_02 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_1LA1RE_0RF0RG_0LF0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_1RA1LE_0LF0LG_0RF0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_1LA1RE_0RF0RG_0RA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_1RA1LE_0LF0LG_0LA0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_1RG1RE_0RF0RG_0RA0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_1LG1LE_0LF0LG_0LA0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_05 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RA1LD_0LC0LG_0LD1RF_0RD---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LA1RD_0RC0RG_0RD1LF_0LD---_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_06 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RF1LD_0LE0LG_1LC0LE_---1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0LF1RD_0RE0RG_1RC0RE_---1LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_07 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA0RD_1RG0LE_0LC---_1RD1RB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA0LD_1LG0RE_0RC---_1LD1LB_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_08 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0LB1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_09 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_10 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD1LA_0RF1LE_---1LB_0RG1RG_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD1RA_0LF1RE_---1RB_0LG1LG_0RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_11 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RA_0LE1RG_1RF0LB_1LB1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_0LD0LA_0RE1LG_1LF0RB_1RB1RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_12 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RB_1LE1LD_---1LA_0RA1LG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LB_1RE1RD_---1RA_0LA1RG_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_13 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RB_1LE1LD_---1LA_0RA1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LB_1RE1RD_---1RA_0LA1RG_1RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_14 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RB_---0LE_0LF1LE_0RA1LE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0LB_---0RE_0RF1RE_0LA1RE_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_15 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RA_0RE0RC_0LF---_1LB1RF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LA_0LE0LC_0RF---_1RB1LF_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_16 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0RF_1LE1RA_1LA1LG_---0LD_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0LD0LF_1RE1LA_1RA1RG_---0RD_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_17 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LD0LG_1RE1LA_1LE1RF_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RD0RG_1LE1RA_1RE1LF_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_18 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1LA_1RE1LD_1RC0LA_1RE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD1RA_1LE1RD_1LC0RA_1LE1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_19 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RF_1LA0LE_1RG0LD_1RB0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LF_1RA0RE_1LG0RD_1LB0LE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_20 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD1RF_1LE0RD_0LA0LC_0RB1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD1LF_1RE0LD_0RA0RC_0LB1LC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_21 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD0RF_0LA1LE_1RA0LB_0RG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD0LF_0RA1RE_1LA0RB_0LG1LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_22 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD0RF_0LA1LE_1RA0LB_1RG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD0LF_0RA1RE_1LA0RB_1LG1LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_23 : ~halts (TM_from_str "1RB1LC_1RC1LD_1RD1RG_0LB0RE_0RA0LF_1LB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1LD1LG_0RB0LE_0LA0RF_1RB1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_24 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LA0RB_1LE1RB_0LF1LF_0LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_0RA0LB_1RE1LB_0RF1RF_0RA0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
