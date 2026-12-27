(* CTL7D_2570.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2570) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF0RG_1RB0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF0LG_1LB0RA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_01 : ~halts (TM_from_str "1RB0RD_1LC1RE_1RD1LC_1RG0LB_1LF1LG_---1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1LD1RC_1LG0RB_1RF1RG_---1RD_1LA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LB_1RE0LC_1RF1RE_1RA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RB_1LE0RC_1LF1LE_1LA1LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LD_1RE0LB_0LF0LE_1LF1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LD0RD_1LE0RB_0RF0RE_1RF1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_04 : ~halts (TM_from_str "1RB0RD_1RC---_0LA1LE_1LC1RE_1RF0LC_0LA1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RA1RE_1RC1LE_1LF0RC_0RA1LG_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2570_05 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LA0RF_1LE1LD_1RF0LD_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RA0LF_1RE1RD_1LF0RD_1LG0LA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_06 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0RD_1LB1RD_1LF0LB_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE0LD_1RB1LD_1RF0RB_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_07 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD1LA_0LE---_1LF1RG_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1RD1RA_0RE---_1RF1LG_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_08 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LE1RD_1RC---_1LF1RA_0LG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_1RE1LD_1LC---_1RF1LA_0RG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_09 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RE_1RE0LG_0RF0RG_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LE_1LE0RG_0LF0LG_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2570_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RF_1LA1RA_1LG1LB_0RD---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD1LF_1RA1LA_1RG1RB_0LD---_1LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_11 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RE_1LE1LF_1RA0LD_0LB---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1LE_1RE1RF_1LA0RD_0RB---_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LE0LG_0LF0LD_1LA1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LF_1RE0RG_0RF0RD_1RA1RA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_13 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LE_1LA1RF_1LF1LE_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0RE_1RA1LF_1RF1RE_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_14 : ~halts (TM_from_str "1RB0RE_0RC1LG_1RD0LD_1LA1LC_1RF1LE_---1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1LD0RD_1RA1RC_1LF1RE_---1LG_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_15 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1LD_1LE1LC_0RG1RF_0LB0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1RD_1RE1RC_0LG1LF_0RB0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_16 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RC1LD_1RA0LE_1RG1RF_0LB---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LC1RD_1LA0RE_1LG1LF_0RB---_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_17 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LC_1LE0LF_1LF1LE_1RG0LD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RC_1RE0RF_1RF1RE_1LG0RD_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_18 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF0LB_0RD0RC_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0RD_1RC0RG_1LF0RB_0LD0LC_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_19 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RA1LD_0RB0LG_0LF1RC_1LA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LA1RD_0LB0RG_0RF1LC_1RA1RB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2570_20 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB0RG_0RA1RF_0RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_0RB0LG_0LA1LF_0LG---_0LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2570_21 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF1LD_1RA1LB_0LD1RA_0LA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LF1RD_1LA1RB_0RD1LA_0RA0LG_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_22 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LA0RD_---1RC_0RG1LF_0LB1RA_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RA0LD_---1LC_0LG1RF_0RB1LA_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_23 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2570_24 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB1LC_1RF0RC_1RC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB1RC_1LF0LC_1LC0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
