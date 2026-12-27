(* CTL7D_4402.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4402) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_00 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0LA_0RE0LE_1LG1RF_1RC0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0RA_0LE0RE_1RG1LF_1LC0LF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1LE_0LA0LF_1RB1RG_0LE---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD1RE_0RA0RF_1LB1LG_0RE---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_02 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0LC_1RE0LD_1RB1RF_0RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RA0RC_1LE0RD_1LB1LF_0LF1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_03 : ~halts (TM_from_str "1RB1LD_1LC0LG_---0LD_1LE1RF_1RA0LB_1RD0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---0RD_1RE1LF_1LA0RB_1LD0LE_1LA1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD1LG_1LD0RA_0LA1LF_1LC1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1LD1RG_1RD0LA_0RA1RF_1RC1RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4402_05 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD0RA_1LE0RF_1LA0LD_1LD---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD0LA_1RE0LF_1RA0RD_1RD---_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_06 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RF1LD_0RE---_1LA0LC_0RF1RE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LF1RD_0LE---_1RA0RC_0LF1LE_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_07 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD1LG_1LE0RE_1RG0LB_0LA1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1LD1RG_1RE0LE_1LG0RB_0RA1RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_08 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_0RA0LE_1LF1RF_0RC1LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RG_---1RD_0LA0RE_1RF1LF_0LC1RC_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_09 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LE0LD_1LB0LG_1LA0RF_0RA1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RE0RD_1RB0RG_1RA0LF_0LA1LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_10 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD0LE_0LA1LC_1LE1LF_0LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_1RD0RE_0RA1RC_1RE1RF_0RG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_11 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LA1RA_---1LE_1LB0LF_0RE0LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1RA1LA_---1RE_1RB0RF_0LE0RG_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_12 : ~halts (TM_from_str "1RB1RC_1LA1RD_1LB0LC_0RD0RE_0RF---_1LG0LB_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LD_1RB0RC_0LD0LE_0LF---_1RG0RB_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_13 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RF_0LE0LF_1LA0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD1LF_0RE0RF_1RA0LC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_14 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RA_1RE1LD_1LF0LA_1RG0LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LA_1LE1RD_1RF0RA_1LG0RG_1LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_15 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD---_0LB1LE_0LF1LD_1RG1RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0RD---_0RB1RE_0RF1RD_1LG1LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_16 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD---_1LB0RF_0LF0LE_0RF0LA_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD---_1RB0LF_0RF0RE_0LF0RA_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_17 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1LE_1LC0RF_1LF0LE_0RF1RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD1RE_1RC0LF_1RF0RE_0LF1LA_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4402_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LD_1RF0LE_1LC1LF_1RA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RD_1LF0RE_1RC1RF_1LA0LB_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4402_19 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LB_0RB0LE_0LC1LF_1RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RB_0LB0RE_0RC1RF_1LB0RD_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
