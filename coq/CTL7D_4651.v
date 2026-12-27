(* CTL7D_4651.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4651) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1RD1RE_1RF0RA_1LB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RB0RD_1LD1LE_1LF0LA_1RB0LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0RC0LF_0LB0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0LC0RF_0RB0RF_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_02 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RC_1LC1RG_0LD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LC_1RC1LG_0RD1RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_03 : ~halts (TM_from_str "1RB1LA_1RC1LC_1RD1RF_1LE---_0LA0RF_1RB0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_1LD1LF_1RE---_0RA0LF_1LB0RG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_04 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE0RD_1LA1RD_1RF1RE_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LE0LD_1RA1LD_1LF1LE_1LA0LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_05 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1RC1LE_0LG1LF_1LA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1LC1RE_0RG1RF_1RA0RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_06 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LG_1LE0RC_0RF1LA_1RD1RF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RG_1RE0LC_0LF1RA_1LD1LF_0LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_07 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LC1RD_1LA1LE_0RA0LF_1RG---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RC1LD_1RA1RE_0LA0RF_1LG---_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_09 : ~halts (TM_from_str "1RB1LD_1LC1RD_---0LD_1RE0LG_0LF0RD_1LD1LA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_---0RD_1LE0RG_0RF0LD_1RD1RA_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LC_0RB0LE_0RF0LD_1RG---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RC_0LB0RE_0LF0RD_1LG---_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_0LA0RC_0LF1LA_1LC1LF_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_0RA0LC_0RF1RA_1RC1RF_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD0LC_1LA1RE_1RA1RD_0LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD0RC_1RA1LE_1LA1LD_0RG0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RA_0LE0LF_---1LA_1LA1RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LA_0RE0RF_---1RA_1RA1LC_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_14 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD1LC_1LE1RF_0RD0LE_1RB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD1RC_1RE1LF_0LD0RE_1LB0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_15 : ~halts (TM_from_str "1RB1LG_1RC1RA_0RD1LE_1LC1RD_0LF0LC_1LA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0LD1RE_1RC1LD_0RF0RC_1RA0RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_16 : ~halts (TM_from_str "1RB1RA_1LB1LC_0LD1LF_1RE---_0RA0LF_1LE0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0RD1RF_1LE---_0LA0RF_1RE0LG_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_17 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RA0LD_1RE0LG_0RE0RF_1RC---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LA0RD_1LE0RG_0LE0LF_1LC---_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_18 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0RG_1LE0RD_0RE1LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0LG_1RE0LD_0LE1RF_1LA0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_19 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_1LE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_1RE0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_20 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LF1LF_1LE0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RF1RF_1RE0RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_21 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RE_0RC0LD_1LA1LE_0LE1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LE_0LC0RD_1RA1RE_0RE1LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_22 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LC1LD_0RA0LG_1RB0LF_0LE1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LE_1RC1RD_0LA0RG_1LB0RF_0RE1RF_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_23 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LD0LC_1RE0LD_1RE0RB_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1RD0RC_1LE0RD_1LE0LB_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4651_24 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD---_0LE1RA_1LB0LF_0RG1LE_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LE_1LD---_0RE1LA_1RB0RF_0LG1RE_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
