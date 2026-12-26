(* CTL7D_2029.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2029) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_00 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RE1LD_1LB0LA_0RA0RF_---1RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LE1RD_1RB0RA_0LA0LF_---1LA_0LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_01 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RE1LD_1LB0LA_0RA0RF_---1RA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LE1RD_1RB0RA_0LA0LF_---1LA_0LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_02 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RF0LD_1LE0RD_0LC0LE_1RF0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LF0RD_1RE0LD_0RC0RE_1LF0LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_03 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD1LB_0LE0LB_1RF0RA_1RA---_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RD1RB_0RE0RB_1LF0LA_1LA---_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD1LB_1RE0LB_0RA0RF_0RD1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RD1RB_1LE0RB_0LA0LF_0LD1LF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_05 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RA1LD_0LE0RG_0LF0LB_0RG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LA1RD_0RE0LG_0RF0RB_0LG---_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_06 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RA1LD_0LE0RG_1LF0LB_1RB---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LA1RD_0RE0LG_1RF0RB_1LB---_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_07 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RA1LD_1RE0LB_1RA0RF_---1LC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LA1RD_1LE0RB_1LA0LF_---1RC_0LE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_08 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0LB_1LD1LE_1LF---_0RA1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0RB_1RD1RE_1RF---_0LA1RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_09 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RD0LB_1LB1RE_0RD0RF_1RC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LD0RB_1RB1LE_0LD0LF_1LC1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_10 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RD0LC_1LE0LA_1RF0LD_0RB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LD0RC_1RE0RA_1LF0RD_0LB0LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_11 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RF0RB_1RE0LB_1LD0RA_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LF0LB_1LE0RB_1RD0LA_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_12 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LB_0RA1LA_1LE1LF_1LD---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RB_0LA1RA_1RE1RF_1RD---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_13 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_0RE1LF_1RE0RA_1RB0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_0LE1RF_1LE0LA_1LB0RB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_1RD1LB_0LF1LF_1LG1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_1LD1RB_0RF1RF_1RG1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_15 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_1RD1LB_0LF1LF_1RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_1LD1RB_0RF1RF_1LA0LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_16 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0RD_1RA1LB_0RF1RC_1RC---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0LD_1LA1RB_0LF1LC_1LC---_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_17 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RD0LB_0RA1LA_1LE1LF_1LD---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LD0RB_0LA1RA_1RE1RF_1RD---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_18 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LA0LD_0LC0LB_1RA0RF_1RE---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RA0RD_0RC0RB_1LA0LF_1LE---_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_19 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LB_1LE0LB_1RF0LD_---0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RB_1RE0RB_1LF0RD_---0LG_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_20 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LD_0LE0LC_1RE0RF_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RD_0RE0RC_1LE0LF_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_21 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LD_0LE0LC_1RE0RF_1RA---_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RD_0RE0RC_1LE0LF_1LA---_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_22 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LD_0LE0LC_1RE0RF_1RA---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RD_0RE0RC_1LE0LF_1LA---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_23 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LD_1RE0LC_1RB0RF_1RA---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RD_1LE0RC_1LB0LF_1LA---_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2029_24 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC0RB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
