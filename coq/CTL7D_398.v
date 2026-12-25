(* CTL7D_398.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 398) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1LE0RE_0LF1RG_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1RE0LE_0RF1LG_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1RE0RA_1LA0RD_1LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1LE0LA_1RA0LD_1RC1RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1RE0RA_1LA1RG_1LC1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1LE0LA_1RA1LG_1RC1RF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LB_1LE0RG_0LA---_1LD0LC_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RB_1RE0LG_0RA---_1RD0RC_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LE_1LD1RE_1RA1LC_---1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RE_1RD1LE_1LA1RC_---1RG_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LE_1LD1RE_1RA1LC_---1LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RE_1RD1LE_1LA1RC_---1RG_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LE_1LD1RE_1RA1LC_---1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RE_1RD1LE_1LA1RC_---1RG_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LE_1LD1RE_1RA1LC_---1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RE_1RD1LE_1LA1RC_---1RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LC_1LE0LC_0LC---_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RC_1RE0RC_0RC---_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LD_1LE1RA_1LD0LG_1RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RD_1RE1LA_1RD0RG_1LA0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RE_0LF0LG_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LE_0RF0RG_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1RE0RF_1LF1RC_1LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1LE0LF_1RF1LC_1RA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LC0LD_1RE1RG_0RA0RB_0LD1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RC0RD_1LE1LG_0LA0LB_0RD1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_1LE0LA_0RG0LF_1RC0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_1RE0RA_0LG0RF_1LC0RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_1RE0LB_1LF0LG_1RG1LF_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_1LE0RB_1RF0RG_1LG1RF_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD0LA_0RE1RA_1LE1RF_1LG0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD0RA_0LE1LA_1RE1LF_1RG0RF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_16 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD0RF_1LE0LA_1LA1LC_1RG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD0LF_1RE0RA_1RA1RC_1LG0RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_17 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LD---_1RE1LA_1LD0LG_1RC0LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0RD---_1LE1RA_1RD0RG_1LC0RA_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_18 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LD1RF_1LE0LG_0LA0LC_0RB0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0RD1LF_1RE0RG_0RA0RC_0LB0RD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_19 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LD1RF_1LE0LG_0LA0LC_0RB0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0RD1LF_1RE0RG_0RA0RC_0LB0RD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_20 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LA_1LC1RE_1RD1RA_0LG0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0RA_1RC1LE_1LD1LA_0RG0LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_21 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0RA_1LA0LG_0LD0RB_1LD1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0LA_1RA0RG_0RD0LB_1RD1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_22 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0LB_1RC1LE_1RF1LE_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0RB_1LC1RE_1LF1RE_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_23 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0LG_1RE0RA_1LF1RE_0LD1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0RG_1LE0LA_1RF1LE_0RD1RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_398_24 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LA_1LC1LG_1RA1RE_---0RG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1RA_1RC1RG_1LA1LE_---0LG_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
