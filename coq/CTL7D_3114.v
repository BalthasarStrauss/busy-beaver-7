(* CTL7D_3114.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3114) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RG_1LA1LD_0RA1RB_0LD1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LG_1RA1RD_0LA1LB_0RD1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3114_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RD_0RE1LB_0LA0LA_0LG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LD_0LE1RB_0RA0RA_0RG1RA_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LD0RE_1LF1RB_1LG0LA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RD0LE_1RF1LB_1RG0RA_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RD_0RF0LE_0LG1RF_1LA1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LD_0LF0RE_0RG1LF_1RA1LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1LG_---0RE_0LA1LE_1RG1LD_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1RG_---0LE_0RA1RE_1LG1RD_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD---_0LE1LD_1LA1RA_0RE1LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD---_0RE1RD_1RA1LA_0LE1RE_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_1LE1LB_1LF0LC_0RB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LE_1RE1RB_1RF0RC_0LB0RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RE_1RC0LG_1RF---_1RC0RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LE_1LC0RG_1LF---_1LC0LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD---_1LD0LE_1LA1LE_0RD0RE_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD---_1RD0RE_1RA1RE_0LD0LE_1LG1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RC_1LE---_1RF0LC_1RB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LC_1RE---_1LF0RC_1LB0RA_1RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_10 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1RE_0LE---_1RF0RE_0LA0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1LD1LE_0RE---_1LF0LE_0RA0LA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_11 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0RF_0LE---_1LA1LF_1LC0LE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0RD0LF_0RE---_1RA1RF_1RC0RE_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_12 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0LA_1LC0RE_1LE1RF_---1LA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0RA_1RC0LE_1RE1LF_---1RA_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LG_1LE---_1LF1RB_0LA0LC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1RG_1RE---_1RF1LB_0RA0RC_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3114_14 : ~halts (TM_from_str "1RB0LG_1LC0LE_---0RD_1RF1LE_0LD1LB_1RA0RA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_---0LD_1LF1RE_0RD1RB_1LA0LA_1RG0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_15 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE0LD_0LE0RF_1RA0LA_1LB0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE0RD_0RE0LF_1LA0RA_1RB0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_16 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_1RE0RC_1RB0LA_1LD1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_1LE0LC_1LB0RA_1RD1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_17 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_1RA0LG_1RF---_1RD0RC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_1LA0RG_1LF---_1LD0LC_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LC_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RC_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_19 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1RE0LA_0RB1LF_1RB1LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1LE0RA_0LB1RF_1LB1RG_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_20 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LA0LD_0LE---_1RF0RE_1LF0LC_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_1RA0RD_0RE---_1LF0LE_1RF0RC_0LB1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3114_21 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LF0LD_1LA---_1LB0RB_1RG1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RF0RD_1RA---_1RB0LB_1LG1LA_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_22 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_1RD0RE_1LF1RA_0LG---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD0RC_1LD0LE_1RF1LA_0RG---_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_0LE0LC_1RE0RF_1LA1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_0RE0RC_1LE0LF_1RA1LA_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3114_24 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LC_1RE0RD_0RF1LA_1LB0RC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RC_1LE0LD_0LF1RA_1RB0LC_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
