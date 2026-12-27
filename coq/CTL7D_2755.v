(* CTL7D_2755.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2755) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_00 : ~halts (TM_from_str "1RB1LB_1LC---_1RD0LC_1LE0RG_1RG1LF_0RD0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1LD0RC_1RE0LG_1LG1RF_0LD0RA_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_01 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD0RA_0RG1RA_1RF1LE_0LG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LD0LA_0LG1LA_1LF1RE_0RG0LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_02 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RE1LD_0LC1LC_0RF0RA_---1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LE1RD_0RC1RC_0LF0LA_---1LG_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LA0LB_0RE1RE_0LF0RF_0RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RA0RB_0LE1LE_0RF0LF_0LA0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_04 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE0LD_0RB0LG_0LF1RC_1LA1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RE0RD_0LB0RG_0RF1LC_1RA1RB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_05 : ~halts (TM_from_str "1RB1LB_1LC1LA_0LE0RD_---0RB_1RF0LF_0RG0LD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0RE0LD_---0LB_1LF0RF_0LG0RD_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_06 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RG1RE_1LB1RF_1RB0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LG1LE_1RB1LF_1LB0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_07 : ~halts (TM_from_str "1RB1LB_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_08 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RF_0LE0LB_1RA1RF_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LF_0RE0RB_1LA1LF_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_1LD0LF_1LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_1RD0RF_1RG0RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA1LG_1LB0LB_1RC0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA1RG_1RB0RB_1LC0LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LB1LE_---1LD_0RD0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RB1RE_---1RD_0LD0RG_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1RF_0RD1RF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1LF_0LD1LF_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LE_1RE0RC_0RG1LF_1LA0LD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RE_1LE0LC_0LG1RF_1RA0RD_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_1RE0LD_1RE0RF_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_1LE0RD_1LE0LF_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_15 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LG_1LE0LF_1RB1LA_1LD0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RG_1RE0RF_1LB1RA_1RD0LF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_16 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1LA0RE_1RC---_0RB0RA_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1LD0RF_1RA0LE_1LC---_0LB0LA_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_17 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LG_---1LE_0RF0LB_0RA1RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RG_---1RE_0LF0RB_0LA1LF_0LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RE_---1RG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LE_---1LG_1RG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_19 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RF1RE_0RB1RG_---0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LF1LE_0LB1LG_---0RG_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_20 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LA_1RB1LC_0RG1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RA_1LB1RC_0LG1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_21 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0LA_0RB1LE_1LA1RF_0RG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD0RA_0LB1RE_1RA1LF_0LG1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_22 : ~halts (TM_from_str "1RB1LC_0LB1LC_1RD0RF_1RG1LE_---0LF_1RD0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1RC_1LD0LF_1LG1RE_---0RF_1LD0RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_23 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_0RE1RB_---1RF_1LG1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_0LE1LB_---1LF_1RG1LG_1RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2755_24 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_1RE1RB_---1RF_1RG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_1LE1LB_---1LF_1LG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
