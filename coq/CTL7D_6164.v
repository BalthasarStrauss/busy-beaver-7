(* CTL7D_6164.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6164) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1RF0LE_1LF1LA_0RE1LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1LF0RE_1RF1RA_0LE1RB_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE1RG_1LC0LA_0RB1RF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE1LG_1RC0RA_0LB1LF_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_02 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_03 : ~halts (TM_from_str "1RB---_1LC0LB_0RC0RD_1RG1LE_0LF0RA_1RD1LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LC0LD_1LG1RE_0RF0LA_1LD1RC_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0LC_0RE0LB_0RF0RF_1RG0RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD0RC_0LE0RB_0LF0LF_1LG0LA_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0LD_1LE0RG_1LB1RF_1RE0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RF0RD_1RE0LG_1RB1LF_1LE0LF_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_06 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_0LE0RF_1RF0RE_0RF1LA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RG0RD_0RE0LF_1LF0LE_0LF1RA_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1LA_0RE0RB_1LE0RF_0LG0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1RA_0LE0LB_1RE0LF_0RG0LG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_08 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1LD_0LB0LE_1RF0RA_1RG0LC_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LD1RD_0RB0RE_1LF0LA_1LG0RC_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LB1LD_0LE1LA_0RA0RF_1RG1LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RB1RD_0RE1RA_0LA0LF_1LG1RF_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_10 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RE_0LF1LB_0RC1LE_1LG0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LE_0RF1RB_0LC1RE_1RG0LA_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_11 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1LD1LE_1RB1RF_0RB0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LG_1RD1RE_1LB1LF_0LB0LF_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_0RE0RB_1RF1LC_1LC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_0LE0LB_1LF1RC_1RC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LA_0LD1RE_0RC1LF_1LG0RB_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RA_0RD1LE_0LC1RF_1RG0LB_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LC0LD_0LD1RA_0RF0RE_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RC0RD_0RD1LA_0LF0LE_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6164_15 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LG1LD_0RE1RG_0LC1RF_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RG1RD_0LE1LG_0RC1LF_1LG---_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_16 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LE0RD_0RF0RC_1RC---_1RG0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RE0LD_0LF0LC_1LC---_1LG0RG_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_17 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_18 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RA_1LE0LF_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD0LA_1RE0RF_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_19 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RG0LD_1RE0LA_1LF---_1LG1LE_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LG0RD_1LE0RA_1RF---_1RG1RE_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_20 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RG0RA_1RE1LB_1RF1RC_1LD0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0LG0LA_1LE1RB_1LF1LC_1RD0LD_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1LE_0RA1LB_0RD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1RE_0LA1RB_0LD1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RE_0RA1LB_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1LE_0LA1RB_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_23 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD1RD_1LE0RC_---1LF_1LA1RC_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD1LD_1RE0LC_---1RF_1RA1LC_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6164_24 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_0LD1RB_0RB0RE_1LF0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_0RD1LB_0LB0LE_1RF0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
