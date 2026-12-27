(* CTL7D_3054.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3054) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_---1RD_1LA0RE_0RD0LA_0LB1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_---1LD_1RA0LE_0LD0RA_0RB1RG_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---1LB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---1RB_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_03 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD---_1RE0RG_1LA0RF_1RD0LB_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD---_1LE0LG_1RA0LF_1LD0RB_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LE_0LE1LD_0RF0LD_1RG---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0RE_0RE1RD_0LF0RD_1LG---_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_05 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0LE_0LE1LD_0LF0LD_1RG---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0RE_0RE1RD_0RF0RD_1LG---_0LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_06 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RA_0RG1RE_1RA1RF_1LA0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LA_0LG1LE_1LA1LF_1RA0RA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_07 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD1LD_1LE0RE_1LG0LA_---0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD1RD_1RE0LE_1RG0RA_---0RE_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_08 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_1LE0LD_0LA1LE_---0LG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_1RE0RD_0RA1RE_---0RG_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_09 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD1RC_1LD1RE_1RG0RA_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD1LC_1RD1LE_1LG0LA_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_10 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RE_1LB0LD_0RF---_1LG0RA_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LE_1RB0RD_0LF---_1RG0LA_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_11 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LA_0LE1RF_1LB1LE_1LA1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RA_0RE1LF_1RB1RE_1RA1LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_12 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD0RA_0LE0LC_1RG1LF_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD0LA_0RE0RC_1LG1RF_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_13 : ~halts (TM_from_str "1RB1LG_1LC0LD_---1LD_1RE1RA_0RF1LB_0RB0RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---1RD_1LE1LA_0LF1RB_0LB0LG_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_14 : ~halts (TM_from_str "1RB1LG_1LC0LG_0LE0RD_0RF1LB_1RD0RE_---1RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RG_0RE0LD_0LF1RB_1LD0LE_---1LA_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_15 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1RD_0LD0RB_0LF0LC_1LA1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1LD_0RD0LB_0RF0RC_1RA1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_16 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RB1RD_1RB1LE_0LF1LD_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LB1LD_1LB1RE_0RF1RD_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_17 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LE0LD_1LC1LE_1LF0LC_1RA0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RE0RD_1RC1RE_1RF0RC_1LA0LA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_18 : ~halts (TM_from_str "1RB1LG_1RC0LB_0LD1RA_---1LE_0RA0LF_0LB1LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0RD1LA_---1RE_0LA0RF_0RB1RD_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_19 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0LA_1LB0RE_1RB1LF_0RC1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0RA_1RB0LE_1LB1RF_0LC1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_20 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RC_1LB0RA_1RA1LF_0LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LC_1RB0LA_1LA1RF_0RA0RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_21 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD1RD_1LE0RE_0LB0LA_---1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD1LD_1RE0LE_0RB0RA_---1RG_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_22 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD0LC_1LE0RF_---1LC_0LF1RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD0RC_1RE0LF_---1RC_0RF1LG_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_23 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0LC_0RC1RD_---1LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0RC_0LC1LD_---1RB_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3054_24 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_1RF0RC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LE_1LF0LC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
