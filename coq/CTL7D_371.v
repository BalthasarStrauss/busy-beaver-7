(* CTL7D_371.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 371) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_00 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LD0LE_0LF1RF_1RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD0RA_1RD0RE_0RF1LF_1LB1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_01 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LF_0LE0LD_0RF1LA_1RF0RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RF_0RE0RD_0LF1RA_1LF0LG_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0LG_1RF1RD_1LC0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0RG_1LF1LD_1RC0LG_0LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0RG_0RF1RD_1LF1RA_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0LG_0LF1LD_1RF1LA_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1RE1LA_1LG0LF_1RD0RF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_1LE1RA_1RG0RF_1LD0LF_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_0RE0LB_1LG0RF_0LC1LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RG_0LE0RB_1RG0LF_0RC1RF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RB0LA_1LC1RE_0RD1RF_0RG---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0LB0RA_1RC1LE_0LD1LF_0LG---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_07 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LE_1RB0LB_0LF---_1LA1LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RE_1LB0RB_0RF---_1RA1RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA0LA_1LB1RE_1RF1RD_1LG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA0RA_1RB1LE_1LF1LD_1RG---_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LB0RF_0LF1RB_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RB0LF_0RF1LB_1LC1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_0LE0RB_0RF1LE_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RF_0RE0LB_0LF1RE_1RG1RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LE_0RF1LE_1LC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA1RE_0LF1RE_1RC1RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1RE1LG_0RA1RD_0LF1LD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1LE1RG_0LA1LD_0RF1RD_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1LE0LG_1LA0RA_1LF0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1RE0RG_1RA0LA_1RF0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RG_0LE1RA_1LB0LG_1RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LG_0RE1LA_1RB0RG_1LB0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_15 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LE_1LG1RC_1LC1RF_1RB0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RE_1RG1LC_1RC1LF_1LB0LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_16 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LG_0LB1LB_1RF1RD_1LD0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RG_0RB1RB_1LF1LD_1RD0LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_17 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0RF_0RB1LG_1RA1LC_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0LF_0LB1RG_1LA1RC_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_18 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0LG_1RE1LD_1LB0RD_1LA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0RG_1LE1RD_1RB0LD_1RA1RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_19 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LA_1LE---_---1LA_1RC1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RA_1RE---_---1RA_1LC1LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_20 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE0LG_1LA1RD_0LC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE0RG_1RA1LD_0RC1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_21 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA1RG_1RF1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA1LG_1LF1RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_22 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0LD1RE_0RF1LF_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0RD1LE_0LF1RF_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LG_0RG1RE_0RF---_0RG1RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RG_0LG1LE_0LF---_0LG1LA_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_371_24 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LC_1LE0LG_1RB---_0RD1RA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RC_1RE0RG_1LB---_0LD1LA_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
