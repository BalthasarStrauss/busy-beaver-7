(* CTL7D_1233.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1233) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RE0RD_1RG1LA_1RF1RC_1LD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LE0LD_1LG1RA_1LF1LC_1RD0RF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RE1LD_1LC---_0RA0LF_1LG0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LE1RD_1RC---_0LA0RF_1RG0RC_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RF1LD_1RE1LG_---0RC_1LA0RD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LF1RD_1LE1RG_---0LC_1RA0LD_0RA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_03 : ~halts (TM_from_str "1RB1LF_1LC0RF_---0LD_1LE1LD_1RA0LA_0LE1RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_---0RD_1RE1RD_1LA0RA_0RE1LG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_04 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LF1LD_0RE1LG_1RG0RA_0LD---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0RF1RD_0LE1RG_1LG0LA_0RD---_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_05 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RA0LD_1LE---_1RA0LF_0LC0RG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0LA0RD_1RE---_1LA0RF_0RC0LG_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_06 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RD0LC_1LB0RE_---1LA_1RC1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0LD0RC_1RB0LE_---1RA_1LC1LG_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_07 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LF1RD_0RB1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RF1LD_0LB1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_08 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA1LD_1RE0LC_---1RB_1RG0LF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA1RD_1LE0RC_---1LB_1LG0RF_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_09 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_0LE0LA_1RE1LD_0RC1RB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_0RE0RA_1LE1RD_0LC1LB_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_10 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_0RE0LA_1RA0RF_0LG0RC_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_0LE0RA_1LA0LF_0RG0LC_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_11 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LD1LC_1LE1RD_1RA0LC_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RD1RC_1RE1LD_1LA0RC_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_12 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RF1LD_0RD0LE_1LF---_1RG0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0LF1RD_0LD0RE_1RF---_1LG0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_13 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE1RA_0RF0RD_1RA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE1LA_0LF0LD_1LA0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_14 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD1RD_0RA1RE_1RF1RC_1LA0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD1LD_0LA1LE_1LF1LC_1RA0RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_15 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LE1LD_1RF1LC_1RG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_0RE1RD_1LF1RC_1LG---_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_16 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_0LC1LD_1RA0RC_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_0RC1RD_1LA0LC_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_17 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RA0LD_0LE1LD_1LC1RB_---1LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LA0RD_0RE1RD_1RC1LB_---1RA_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_18 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LC_0RE0RA_0RF1RC_1LB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LD0RC_0LE0LA_0LF1LC_1RB1LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_19 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RD0LC_1LE0LA_1LA1RE_1LG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LD0RC_1RE0RA_1RA1LE_1RG1RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_20 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE0LD_0RB1RB_---0LF_1LB1LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LE0RD_0LB1LB_---0RF_1RB1RA_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_21 : ~halts (TM_from_str "1RB1LF_1LC1LA_---1LD_1RE1LD_1LB0RD_1LC0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_---1RD_1LE1RD_1RB0LD_1RC0RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_22 : ~halts (TM_from_str "1RB1LF_1LC1LA_0LD0LC_1RE0RG_1RD1LB_---0LB_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_0RD0RC_1LE0LG_1LD1RB_---0RB_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_23 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LA1RD_0RC1LE_---0RA_0LG1RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1RA1LD_0LC1RE_---0LA_0RG1LB_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1233_24 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LA1RD_0RC1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1RA1LD_0LC1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
