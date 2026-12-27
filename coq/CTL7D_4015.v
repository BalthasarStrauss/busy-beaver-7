(* CTL7D_4015.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4015) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0LD_0RB0LF_0LF1RC_1LA1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE0RD_0LB0RF_0RF1LC_1RA1RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RA1LD_0LE1LB_1RF0LA_0RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LA1RD_0RE1RB_1LF0RA_0LF0LC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4015_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LB1LA_1RC0RA_0RC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RB1RA_1LC0LA_0LC0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_04 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LD0LC_1RE0RF_1RD0LF_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0RD0RC_1LE0LF_1LD0RF_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RF0LD_1LE0LA_0LB0RB_1RD1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LF0RD_1RE0RA_0RB0LB_1LD1LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_0RE---_1LC0RF_1LF1RA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_0LE---_1RC0LF_1RF1LA_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_07 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_08 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LA_1LE0RD_0RC0LF_1LG1LE_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RA_1RE0LD_0LC0RF_1RG1RE_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_09 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_0LE0RC_1RF1RE_1LC1RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RG_0RE0LC_1LF1LE_1RC1LB_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_10 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB1RE_1LC1LD_0LF0RF_0RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RB1LE_1RC1RD_0RF0LF_0LG0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_11 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RA_1RC0LE_0LA1LD_---0RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LA_1LC0RE_0RA1RD_---0LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_12 : ~halts (TM_from_str "1RB1LG_1RC0LG_0LD0RA_1RF1RE_1RF---_1LC0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0RD0LA_1LF1LE_1LF---_1RC0LD_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_13 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0LF_0LE0RA_---1LC_0LA1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD0RF_0RE0LA_---1RC_0RA1RG_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_14 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RA_1LE0RF_1RB0LF_1LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD0LA_1RE0LF_1LB0RF_1RE1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_15 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1RF0RC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1LE_1LF0LC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_16 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RF_1LB1LE_---1LF_1RB0LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LF_1RB1RE_---1RF_1LB0RA_0RD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_17 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LE_---1LE_1LA0LB_1LD1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RE_---1RE_1RA0RB_1RD1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_18 : ~halts (TM_from_str "1RB1RA_0LC0LE_1RF1LD_0RE1LC_1RC1LB_1RG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RE_1LF1RD_0LE1RC_1LC1RB_1LG0LC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_19 : ~halts (TM_from_str "1RB1RA_0LC0RG_0RF0LD_1RA0LE_1LD1RC_1LF1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_0LF0RD_1LA0RE_1RD1LC_1RF1RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_20 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RB_1LE1LD_1RB1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LB_1RE1RD_1LB1RF_0RD0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_21 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LA0LF_1LE0RG_1LC---_1LC0LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_1RA0RF_1RE0LG_1RC---_1RC0RD_1LB0LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_22 : ~halts (TM_from_str "1RB1RA_0RC1LE_0RD1LC_1LD0LA_1LB1LF_---0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_0LD1RC_1RD0RA_1RB1RF_---0RG_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_23 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LB_1LB0RE_1RF1RG_1RD1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RB_1RB0LE_1LF1LG_1LD1LB_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4015_24 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD0RB_1RD1LE_---1LF_1LG0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RD0LB_1LD1RE_---1RF_1RG0RB_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
