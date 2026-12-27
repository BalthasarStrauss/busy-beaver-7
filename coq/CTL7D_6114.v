(* CTL7D_6114.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6114) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC0LB_0RA1LD_1LA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC0RB_0LA1RD_1RA0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_0LG0LE_0RE1LB_0LA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_0RG0RE_0LE1RB_0RA1RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_02 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RF1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LF1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_03 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD---_0RA1LE_0LG1LD_1RA0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD---_0LA1RE_0RG1RD_1LA0RC_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_04 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD---_0RB1LE_0LG1LD_1RA0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD---_0LB1RE_0RG1RD_1LA0RC_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LE_0RA1LE_1LC0LC_0RB1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RE_0LA1RE_1RC0RC_0LB1LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD---_0LD1LE_0LE1RA_0RF0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD---_0RD1RE_0RE1LA_0LF0LG_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_1RE0RF_1LE0LB_1LF0RA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_1LE0LF_1RE0RB_1RF0LA_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_08 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0LB_1RE0RF_1LC---_1LF0RA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD0RB_1LE0LF_1RC---_1RF0LA_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_09 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LD_0RE1LD_0RF1LB_1RA0LA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD0RD_0LE1RD_0LF1RB_1LA0RA_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_10 : ~halts (TM_from_str "1RB0RG_0LC---_1LF1LD_1LE1LD_1LF1RE_0RA0LC_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RF1RD_1RE1RD_1RF1LE_0LA0RC_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE---_0LE1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE---_0RE1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_12 : ~halts (TM_from_str "1RB0RG_0RC1LF_0RD0RF_1LE---_0LE1RA_1LG0RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_0LD0LF_1RE---_0RE1LA_1RG0LA_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6114_13 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC0LD_0RA0LE_1LF1LA_1LD0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC0RD_0LA0RE_1RF1RA_1RD0RF_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_14 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RA1LD_1RE0LG_0RF0LE_0RB---_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LA1RD_1LE0RG_0LF0RE_0LB---_1LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_15 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LD0LB_1LE0RE_0RF1LC_---0RA_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_1RD0RB_1RE0LE_0LF1RC_---0LA_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_16 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD1RC_1LF1LE_1LA0LD_0RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD1LC_1RF1RE_1RA0RD_0LC0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE0LE_1LE1LF_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LE0RE_1RE1RF_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE1LF_0LE1LD_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LE1RF_0RE1RD_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1RE1LE_1RD0LC_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_1LE1RE_1LD0RC_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE0LD_0RB0LF_1LF1RB_0RA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE0RD_0LB0RF_1RF1LB_0LA1RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_21 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_1LE0RD_0LE1LF_1LG1RB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_1RE0LD_0RE1RF_1RG1LB_1LE0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0RB1LE_0LA0LD_0LC1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0LB1RE_0RA0RD_0RC1LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_23 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LA0RD_1RC0RA_---1RF_1RD0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1RA0LD_1LC0LA_---1LF_1LD0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6114_24 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_0LD1RA_0RF0RG_1LG0RA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_0RD1LA_0LF0LG_1RG0LA_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
