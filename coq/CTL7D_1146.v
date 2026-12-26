(* CTL7D_1146.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1146) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1RA_1LG0LE_0RB1LA_1RG---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF1LA_1RG0RE_0LB1RA_1LG---_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RF1LD_1LA0LF_0RC1RB_0RG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LF1RD_1RA0RF_0LC1LB_0LG0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LD_1LE0LG_1RB1LB_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RD_1RE0RG_1LB1RB_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_03 : ~halts (TM_from_str "1RB0LD_1LC1LB_0RF0LD_1LE0LG_1RF1LE_1LB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_0LF0RD_1RE0RG_1LF1RE_1RB0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1146_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RA1LB_1LC1LA_0RC0RF_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LA1RB_1RC1RA_0LC0LF_1LG0LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_0LE0LA_1RE0RF_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_0RE0RA_1LE0LF_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD1LD_1RE0LC_1RF0LD_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1LD1RD_1LE0RC_1LF0RD_0LA1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RG_1RE1LE_0LF0RG_0RB0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LG_1LE1RE_0RF0LG_0LB0RG_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_1RA0LA_1RF1RF_0RG1RC_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LE_1LA0RA_1LF1LF_0LG1LC_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_1RA0LA_1RF1RF_1RG0LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LE_1LA0RA_1LF1LF_1LG0RG_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_1RA0LA_1RF1RF_1RG0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LE_1LA0RA_1LF1LF_1LG0LG_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_11 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE1LF_0LG0RD_0LA0RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE1RF_0RG0LD_0RA0LA_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1RF_0LF1LE_0RB0LF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_1RE1LF_0RF1RE_0LB0RF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_13 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RB_0RA1LE_0LF1LG_0RB0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LB_0LA1RE_0RF1RG_0LB0RE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_14 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD---_1RE0RF_0LF0RG_1LA1RF_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_0LD---_1LE0LF_0RF0LG_1RA1LF_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_15 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RA_1LE1LE_1RF1LA_1RC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LA_1RE1RE_1LF1RA_1LC1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_16 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_0LF1LE_1RF1LA_---1RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_0RF1RE_1LF1RA_---1LG_0RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_17 : ~halts (TM_from_str "1RB0LD_1RC0LC_1RD0LB_1LC0RE_1RF---_1RG1RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1LD0RB_1RC0LE_1LF---_1LG1LA_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_18 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RG_1LA0LA_1RA1RF_0RA0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LG_1RA0RA_1LA1LF_0LA0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_19 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RG_1LA0LA_1LA1RF_0RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LG_1RA0RA_1RA1LF_0LA---_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RF_1RE0LA_1RB---_0RG1RE_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LF_1LE0RA_1LB---_0LG1LE_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_21 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RC_0RG1LE_1RG1LA_---0LB_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LC_0LG1RE_1LG1RA_---0RB_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RF_1LA0RE_1LC---_0RG1RB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LF_1RA0LE_1RC---_0LG1LB_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_1LE0LD_0LC0RD_0RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LF_1RE0RD_0RC0LD_0LE1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1146_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LB_1RD0LE_1LB1LF_1LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0RB_1LD0RE_1RB1RF_1RE0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
