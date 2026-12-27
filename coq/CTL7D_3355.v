(* CTL7D_3355.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3355) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_00 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD---_1LE0LA_0RF0LD_1LA0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD---_1RE0RA_0LF0RD_1RA0RF_1LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3355_01 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD0RA_1LE---_0LA1LF_0LD0LA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD0LA_1RE---_0RA1RF_0RD0RA_0LF1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LB_1LB0RF_0LB0LA_0RA1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RB_1RB0LF_0RB0RA_0LA1LC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3355_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD0LB_1LC1RE_1RD0RD_1LA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD0RB_1RC1LE_1LD0LD_1RA0RC_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_04 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RA_1RE0LD_1LF1RC_1LB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LA_1LE0RD_1RF1LC_1RB1RF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_05 : ~halts (TM_from_str "1RB0LG_0RC1RD_1RD---_1LE0RB_0LF1LD_0LA0RD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1LD---_1RE0LB_0RF1RD_0RA0LD_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3355_06 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LD_0RE1LA_1RF---_1LB0RC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_0LD0RD_0LE1RA_1LF---_1RB0LC_0RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_07 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_1RA0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_1LA0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_0LC0RC_1LF0LC_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_0RC0LC_1RF0RC_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3355_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LC1LG_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RC1RG_0LG0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0LD_1LE0LE_1RB0LA_1LF0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LF0RD_1RE0RE_1LB0RA_1RF0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1LF0RE_1RD1LE_0LF0LA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1RF0LE_1LD1RE_0RF0RA_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE1LD_1LA0RF_0RD0LC_1RD1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RE1RD_1RA0LF_0LD0RC_1LD1LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD0LC_1RE0RF_1RD1RF_1LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RD0RC_1LE0LF_1LD1LF_1RG1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_14 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF1RD_0RB1RE_0LC1RC_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LF1LD_0LB1LE_0RC1LC_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF0LD_1RE0LE_0RB0LG_1RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF0RD_1LE0RE_0LB0RG_1LA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_0RE1LG_1LA1LE_0LE1RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_0LE1RG_1RA1RE_0RE1LA_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_17 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RD_1RE0LF_1RF1RA_1LE0LA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LD_1LE0RF_1LF1LA_1RE0RA_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LF0RC_0RC1LA_0LG1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RF0LC_0LC1RA_0RG1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_19 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LD_1LA1LC_---1RF_1RA0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RD_1RA1RC_---1LF_1LA0LA_0LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LF0LE_1LA0LC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RF0RE_1RA0RC_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3355_21 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD0RG_1RE1RF_1LF1LB_0LA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD0LG_1LE1LF_1RF1RB_0RA0RB_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3355_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RD_1LA1LE_1LD0RF_0RD0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1LD_1RA1RE_1RD0LF_0LD0RE_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_23 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD1RB_1LE0RG_1LF---_1LA1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD1LB_1RE0LG_1RF---_1RA1RA_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3355_24 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0LF_1LE---_1RF1RE_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RB0RF_1RE---_1LF1LE_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
