(* CTL7D_4053.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4053) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0RF1LF_1LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0LF1RF_1RG0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_01 : ~halts (TM_from_str "1RB1LE_1LC1LB_0LE0LD_1LB1LG_1RF0LE_0RE0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0RE0RD_1RB1RG_1LF0RE_0LE0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_02 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LB_1LA0RC_1RF---_0RG1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD0RB_1RA0LC_1LF---_0LG1LF_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LD0LC_1RD1LB_---0RF_1LC1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_0RD0RC_1LD1RB_---0LF_1RC1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_04 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LD_1RE0LA_1RF0LA_1RG1RB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0RD_1LE0RA_1LF0RA_1LG1LB_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RE_0LA0RC_0LG0LF_1RG0LA_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LE_0RA0LC_0RG0RF_1LG0RA_0LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_06 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1LF_0LE1LE_1RF0LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD1RF_0RE1RE_1LF0RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_0LD1RB_0LA1LD_0RG0LF_0LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0RD1LB_0RA1RD_0LG0RF_0RG0LC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0RA_0LE---_1LF0LC_1RG0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0LA_0RE---_1RF0RC_1LG0RE_1RA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA---_0RF0LA_1RA0LD_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA---_0LF0RA_1LA0RD_0LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RA_0RA1LE_---1LF_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD1LA_0LA1RE_---1RF_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LE_1RE0LB_1LA0LB_0RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RE_1LE0RB_1RA0RB_0LC1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RF_1RE0LA_0LB0LD_0RE0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LF_1LE0RA_0RB0RD_0LE0LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LB_0RE1RB_1LC0RB_0LG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RB_0LE1LB_1RC0LB_0RG---_1RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LB_1LA---_0RF1LE_0RG1LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RB_1RA---_0LF1RE_0LG1RA_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_15 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LD1LC_0RE0LD_1LA1RE_---1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1RD1RC_0LE0RD_1RA1LE_---1RG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_16 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RD_1RE1RF_1LA1RC_1RG0LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LD_1LE1LF_1RA1LC_1LG0RA_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_17 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RG_1RE0LG_0RB1RF_1LD0RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LG_1LE0RG_0LB1LF_1RD0LD_0RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_18 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD---_1RE0LB_1LF0RA_1RE1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD---_1LE0RB_1RF0LA_1LE1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_19 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD0LA_1LE0RB_1RA1LB_---1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD0RA_1RE0LB_1LA1RB_---1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4053_20 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1RA_1RE---_1LA1LG_1LG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1LA_1LE---_1RA1RG_1RG0RA_1LA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_21 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RA_1LB---_1LA1LG_1RG0RE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1LA_1RB---_1RA1RG_1LG0LE_0RA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_22 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RF_1LE1LE_0LA0LE_1RB0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1LF_1RE1RE_0RA0RE_1LB0RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_23 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4053_24 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0LB_1RE1LD_1LA1LG_1LD1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0RB_1LE1RD_1RA1RG_1RD1LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
