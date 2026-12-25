(* CTL7D_157.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 157) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_00 : ~halts (TM_from_str "1RB1RD_1LC0LG_---0LD_1LE0RF_1RA1LE_0LB1RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_---0RD_1RE0LF_1LA1RE_0RB1LF_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_---1LD_0RA1LE_0LD0LF_1RA0LB_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_---1RD_0LA1RE_0RD0RF_1LA0RB_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_1RE0RE_1RF1RE_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0RB_1LE0LE_1LF1LE_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD0LC_1RE0RF_1RF---_0LB0LG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD0RC_1LE0LF_1LF---_0RB0RG_0RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1RC_0RB0LE_1LC0LF_0LE0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1LC_0LB0RE_1RC0RF_0RE0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1RC_0RB0RE_---1LF_0LG0RG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1LC_0LB0LE_---1RF_0RG0LG_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RC_0RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LC_0LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RC_0RG0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LC_0LG0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RC_1LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LC_1RD0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RC_1LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LC_1RD1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RD_0RG0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LD_0LG0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RD_1LD0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LD_1RD0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RD_1LG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LD_1RG1RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0RF1RC_1LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0LF1LC_1RD1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA1LC_1LG0RE_0LF1RC_0LF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LA1RC_1RG0LE_0RF1LC_0RF1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_15 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LF0LD_1LE1RG_0RA0LB_1LE---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RF0RD_1RE1LG_0LA0RB_1RE---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_16 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LA0LD_1LE0LA_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RA0RD_1RE0RA_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_17 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LA0LD_1LE0LF_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RA0RD_1RE0RF_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_18 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LA0LB_---0RE_1LB1RF_1LG1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RA0RB_---0LE_1RB1LF_1RG1LG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_19 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LA0LB_---1LE_1LB1RF_0RA0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RA0RB_---1RE_1RB1LF_0LA0LG_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_20 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LA0LB_0RA0RE_0RG1RF_1LB1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RA0RB_0LA0LE_0LG1LF_1RB1LD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_21 : ~halts (TM_from_str "1RB1RD_1LC1LD_0LF0RD_0LC0RE_1LD1RA_1LG0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0RF0LD_0RC0LE_1RD1LA_1RG0RB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_22 : ~halts (TM_from_str "1RB1RD_1LC1LE_---0LD_1LA0LG_1RF1LE_1LG0RE_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_---0RD_1RA0RG_1LF1RE_1RG0LE_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_23 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE1RF_0LG0RA_0RE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_1LE1LF_0RG0LA_0LE0RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_157_24 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA0LB_1RE1RG_1RA1LF_---0RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA0RB_1LE1LG_1LA1RF_---0LA_0RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
