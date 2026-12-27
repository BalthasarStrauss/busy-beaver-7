(* CTL7D_5546.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5546) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_00 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0RD_1LE1RD_0LF1LG_0RA1LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD0LD_1RE1LD_0RF1RG_0LA1RE_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5546_01 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD0RF_1RE1LA_1LF0LE_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1LD0LF_1LE1RA_1RF0RE_1LA0RE_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_02 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0LD_0RF0RD_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0RD_0LF0LD_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_03 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RE_1LF0RG_1LE1RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LE_1RF0LG_1RE1LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_04 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_1RE0LF_0RG1RD_1LC1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_1LE0RF_0LG1LD_1RC1RF_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_05 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LB_0RA1LE_1RA1LF_0LG0LF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RB_0LA1RE_1LA1RF_0RG0RF_0LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RE0RA_1LE1RA_1LB1LF_---1LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LE0LA_1RE1LA_1RB1RF_---1RG_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_0RA1LF_0RF---_1RG0LF_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_0LA1RF_0LF---_1LG0RF_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_1LA0RG_1LE0RF_---0RD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_1RA0LG_1RE0LF_---0LD_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE---_0RB1LF_1LF0RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE---_0LB1RF_1RF0LG_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_10 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF0LD_0RB0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF0RD_0LB0RG_0RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_11 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1LG_1LC0RE_1LB0RF_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1RG_1RC0LE_1RB0LF_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_12 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RF1LD_1RA0LG_0LF0RF_1RD0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_0LF1RD_1LA0RG_0RF0LF_1LD0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_13 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RA_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LA_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_14 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1RE_0RA0LG_0RF1RC_1RC---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1LE_0LA0RG_0LF1LC_1LC---_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD0LB_1RE0RD_0LE1RF_0RG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD0RB_1LE0LD_0RE1LF_0LG---_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_0RA0LF_1RF1RA_0LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_0LA0RF_1LF1LA_0RC1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_17 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RD1LA_---1RA_1LF1RE_1LG0LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LD1RA_---1LA_1RF1LE_1RG0RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_18 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1LC0RG_0RF1RF_0LD1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1RC0LG_0LF1LF_0RD1LE_1RB---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_19 : ~halts (TM_from_str "1RB0RE_1LC1LA_0RA1LD_0LC0LG_1LG0RF_1RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0LA1RD_0RC0RG_1RG0LF_1LE1RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_20 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LC_0RA0RB_1LB0RF_1RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RC_0LA0LB_1RB0LF_1LG1LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1LF0LG_0RB---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RE_1RF0RG_0LB---_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA1LD_0LC0LB_0RG0LF_1RD0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA1RD_0RC0RB_0LG0RF_1LD0LF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RD0LC_1LB0RA_1RA1LE_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LD0RC_1RB0LA_1LA1RE_---0RG_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5546_24 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LE1RB_0RF1LE_---1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RE1LB_0LF1RE_---1RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
