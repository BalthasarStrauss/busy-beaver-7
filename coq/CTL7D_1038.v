(* CTL7D_1038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0LE1LD_1RF0LE_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0RE1RD_1LF0RE_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LD_0RG0RF_1RA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RD_0LG0LF_1LA1RA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_1RE1LC_1RA0LE_1RG1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_1LE1RC_1LA0RE_1LG1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_03 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_1RG1LE_0LF0LE_0LG1LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_1LG1RE_0RF0RE_0RG1RF_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_04 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RG_0LB0LE_1RF0LE_0RC---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LG_0RB0RE_1LF0RE_0LC---_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1038_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB0RG_0RF1LE_1LD0LE_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0RB0LG_0LF1RE_1RD0RE_0LA1LF_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RF_0RC0LA_1LF---_0LG0RD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0LF_0LC0RA_1RF---_0RG0LD_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD1RA_1LE1RB_0LF0RD_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0LD1LA_1RE1LB_0RF0LD_0RA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_08 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD1RA_0LE1RE_1RF0LG_1LE---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0RD1LA_0RE1LE_1LF0RG_1RE---_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_09 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0LE_1LG0LA_1RF0LF_1RD1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0RE_1RG0RA_1LF0RF_1LD1RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_10 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD---_0LE1LD_1RF1LF_1RA0LG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD---_0RE1RD_1LF1RF_1LA0RG_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1038_11 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD1LE_1LC1RA_0RG1LF_0RC0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1LD1RE_1RC1LA_0LG1RF_0LC0RC_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_12 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RF_0LA0LE_0LC0LB_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0LF_0RA0RE_0RC0RB_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_13 : ~halts (TM_from_str "1RB0RF_0LC---_0LG1LD_1RE0LF_1RA0RD_1RD1LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0RG1RD_1LE0RF_1LA0LD_1LD1RC_0RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_14 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB1RA_0LF0LB_1RG0RF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1RB1LA_0RF0RB_1LG0LF_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_15 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1RD_1LE---_0RA0LF_0LG0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1LD_1RE---_0LA0RF_0RG0RB_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_16 : ~halts (TM_from_str "1RB0RF_0LC0RD_---0LD_1LE0LA_0LF1LE_1RG0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_---0RD_1RE0RA_0RF1RE_1LG0RG_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_17 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LA_0RE1LE_1RC1RG_---0LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RD1RA_0LE1RE_1LC1LG_---0RB_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1038_18 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RE1LD_1LC0LC_0RG1RF_---1RA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1LE1RD_1RC0RC_0LG1LF_---1LA_0RA1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_19 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LE1LD_0LE1LB_1RA0LC_1RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RE1RD_0RE1RB_1LA0RC_1LE1LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1038_20 : ~halts (TM_from_str "1RB0RF_0LC1LB_0LD1LB_1RE0RB_1RD0RA_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0RD1RB_1LE0LB_1LD0LA_0LG1LD_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_21 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_0LE0LD_1RE1LC_1LD1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_0RE0RD_1LE1RC_1RD1LG_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_22 : ~halts (TM_from_str "1RB0RF_0RC0LC_0LD1LE_1LB1RD_1RA0LA_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_0RD1RE_1RB1LD_1LA0RA_0LD1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_23 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD0RG_0LE1RA_1LB1LE_1RC0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD0LG_0RE1LA_1RB1RE_1LC0RF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1038_24 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LC_0LE1LD_1RF0LF_0RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RC_0RE1RD_1LF0RF_0LA0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
