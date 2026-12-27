(* CTL7D_2603.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2603) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF0RD_0LC0RE_0RB1LA_1LA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF0LD_0RC0LE_0LB1RA_1RA0RC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA1LA_0LF1RE_1RF---_1RC0RD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LA1RA_0RF1LE_1LF---_1LC0LD_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LB_1LE1RF_1RF---_1RG0LB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RB_1RE1LF_1LF---_1LG0RB_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0LD_0LE1RC_1LC---_1LB0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0RD_0RE1LC_1RC---_1RB0LG_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_04 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD0LC_1RD0RE_1LB1RF_1LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RD0RC_1LD0LE_1RB1LF_1RG1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_05 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RF0RD_0LE1RE_1RC---_1LA0RC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LF0LD_0RE1LE_1LC---_1RA0LC_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2603_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA0RD_1RF0LE_0RD0LB_1LE0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RA0LD_1LF0RE_0LD0RB_1RE0LF_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1RA1LG_1RC---_0RB1RA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1LA1RG_1LC---_0LB1LA_0RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_1LB1LE_---1LD_1RB1LB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LF_1RB1RE_---1RD_1LB1RB_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_09 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RA_0LE0LB_1RE1RF_1RA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB0LA_0RE0RB_1LE1LF_1LA---_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_1LE0LD_0LF1LA_0RA1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_1RE0RD_0RF1RA_0LA1RB_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_1LE1RA_1LG1LF_1LG1RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_1RE1LA_1RG1RF_1RG1LF_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RB_1RE---_0LF1LE_0RB1LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LB_1LE---_0RF1RE_0LB1RA_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RA_1LE0LD_1RF0LE_1RF0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LA_1RE0RD_1LF0RE_1LF0LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0LF_1LE0RA_---0LC_1LA1LC_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0RF_1RE0LA_---0RC_1RA1RC_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG0LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG0RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_16 : ~halts (TM_from_str "1RB0RA_0LB1LC_1RD1LF_0LF0RE_1RA0LG_1LE1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1LD1RF_0RF0LE_1LA0RG_1RE1RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1RF---_1RA1LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1LF---_1LA1RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_18 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_0LE1LG_1RA---_1RC0LB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_0RE1RG_1LA---_1LC0RB_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_19 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LD1LC_0LE1LB_1LA0LB_1RG---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_0RD1RC_0RE1RB_1RA0RB_1LG---_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2603_20 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF0LD_1RA0LG_1RC1LD_---1RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RF0RD_1LA0RG_1LC1RD_---1LD_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE1LF_0LB0LE_1RG1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE1RF_0RB0RE_1LG1LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_22 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0RC_1LE0LD_0LF0LD_0RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD0LC_1RE0RD_0RF0RD_0LA0RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2603_23 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LC_1RE0LC_0LF0RF_1LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0RC_1LE0RC_0RF0LF_1RA0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2603_24 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LA0LD_1LE1LF_1LB---_0LG0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RA0RD_1RE1RF_1RB---_0RG0RD_1RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
