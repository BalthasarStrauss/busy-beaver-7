(* CTL7D_4308.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4308) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1LA_1RE1RF_1RB1RD_0LC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1RA_1LE1LF_1LB1LD_0RC0RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_0RE0LD_1LA1RE_0LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_0LE0RD_1RA1LE_0RG0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_02 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RC0LD_1LB1RE_1RF1RG_0RD0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LC0RD_1RB1LE_1LF1LG_0LD0LC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_03 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0RF1LB_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0LF1RB_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_05 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LF_1RE0RA_---0LC_1RA1LC_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RF_1LE0LA_---0RC_1LA1RC_0LD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_06 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LF_1RE0RA_---0LC_1RA1LC_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RF_1LE0LA_---0RC_1LA1RC_0LD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_07 : ~halts (TM_from_str "1RB1LC_1LA0LE_0LD0LG_1LE0RD_1RF0LB_1RD0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_0RD0RG_1RE0LD_1LF0RB_1LD0LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_08 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LF_---1RE_1LG1RB_0LD1LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD0RF_---1LE_1RG1LB_0RD1RA_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LA_1LE1LD_1LA1RE_0RG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RA_1RE1RD_1RA1LE_0LG1RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_0LE0RB_1RF---_1RG0RD_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_0RE0LB_1LF---_1LG0LD_0LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RA0LE_1LC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LA0RE_1RC1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RA0LE_1LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LA0RE_1RE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_---1LD_1LE0RC_0LF0LA_0LG0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_---1RD_1RE0LC_0RF0RA_0RG0RF_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_14 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_0LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_0RG0RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_15 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RC_1LE0LA_1RB1RE_0RG0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA1LC_1RE0RA_1LB1LE_0LG0LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_16 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LF_0RE0LA_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RF_0LE0RA_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_17 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0RG_1RE1LA_1RC0RA_0RF0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0LG_1LE1RA_1LC0LA_0LF0RC_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_18 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0RG_1RE1LA_1RC0RA_0RF0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0LG_1LE1RA_1LC0LA_0LF0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_19 : ~halts (TM_from_str "1RB1LD_1LC0RC_0LD0LD_1LE0RB_1RF0LE_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0RD0RD_1RE0LB_1LF0RE_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RA0LD_1LA0LB_0RF1RB_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0LA0RD_1RA0RB_0LF1LB_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_21 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA0LD_1LA0LB_0RF1RB_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA0RD_1RA0RB_0LF1LB_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_22 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RD1LC_1LA0LA_---1RF_1RG0RE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LD1RC_1RA0RA_---1LF_1LG0LE_1LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_23 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF0RA_1RA1LE_1LC0LD_---0RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF0LA_1LA1RE_1RC0RD_---0LG_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4308_24 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE0RA_0LE1LG_0RB1LF_---1LA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LE0LA_0RE1RG_0LB1RF_---1RA_0LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
