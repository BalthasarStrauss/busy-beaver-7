(* CTL7D_1899.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1899) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_00 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RE0LD_1LA0LG_1LA0RE_---1RA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LE0RD_1RA0RG_1RA0LE_---1LA_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_01 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RE0LD_1RC0LG_1LA0RE_---1RA_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LE0RD_1LC0RG_1RA0LE_---1LA_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_02 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RE1LD_0LE0RF_0RB1RA_1LG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LE1RD_0RE0LF_0LB1LA_1RG0RB_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_03 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RE1LD_0LE0RF_0RB1RA_1RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LE1RD_0RE0LF_0LB1LA_1LG0RB_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_04 : ~halts (TM_from_str "1RB1RF_1LC1RD_---0LD_1LE1RA_1LF1LG_0RB1LC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_---0RD_1RE1LA_1RF1RG_0LB1RC_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_---1LD_1LE1RA_1LF1LG_0RB1RD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_---1RD_1RE1LA_1RF1RG_0LB1LD_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_---1LD_1LE1RA_1LF1LG_0RB1RD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_---1RD_1RE1LA_1RF1RG_0LB1LD_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_---1RB_1LE0LD_0RA1LB_1RG0RA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_---1LB_1RE0RD_0LA1RB_1LG0LA_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LC_1RE1LC_0RF---_1RA1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RD0RC_1LE1RC_0LF---_1LA1RG_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_09 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE1LA_0RF1RE_1LC1RB_---0RG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RE1RA_0LF1LE_1RC1LB_---0LG_1RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE1LA_1RG0RE_0RB1LA_---0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RE1RA_1LG0LE_0LB1RA_---0RE_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_11 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LD_1LE0LA_0RA0LG_0RA---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RA0RD_1RE0RA_0LA0RG_0LA---_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_---0LD_0RA1LB_1LD0LE_1RG0RA_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_---0RD_0LA1RB_1RD0RE_1LG0LA_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_---0LD_1RA1LF_1LA0RB_1LD0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_---0RD_1LA1RF_1RA0LB_1RD0RG_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_---1LD_1LE0LG_1RA1LF_0LC0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_---1RD_1RE0RG_1LA1RF_0RC0LG_1LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_15 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_1RG0LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_16 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_1LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_1RG1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_17 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_0LF0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_0RF0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_1LF0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_1RF0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_1LF0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_1RF0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_20 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB1LF_0LG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB1RF_0RG0RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB1LF_1LG0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB1RF_1RG0RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB1LG_0LF0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB1RG_0RF0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LA1LD_1RE0RA_1RG1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RA1RD_1LE0LA_1LG1LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1899_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0LG_1RA0RB_0RE---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0RG_1LA0LB_0LE---_0LD1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
