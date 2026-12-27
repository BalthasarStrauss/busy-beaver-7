(* CTL7D_4468.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4468) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_0LE1RA_1LF---_1RG1LF_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_0RE1LA_1RF---_1LG1RF_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_01 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RE1LB_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LE1RB_0LG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1LC_0RG0RE_1LB0RC_1LE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA1RC_0LG0LE_1RB0LC_1RE0RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD0RE_1LD1RE_1LA0LD_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD0LE_1RD1LE_1RA0RD_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_04 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RE_0RE---_1RA1LF_0LG1RG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LE_0LE---_1LA1RF_0RG1LG_0RD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE0LD_1RA1LB_0LF0LG_0RD1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE0RD_1LA1RB_0RF0RG_0LD1LA_---1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_06 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LA_1LD0LE_0LF1LE_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RA_1RD0RE_0RF1RE_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_07 : ~halts (TM_from_str "1RB0RB_0LC1LE_0RD0LC_1LA0LE_1LC0LF_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RE_0LD0RC_1RA0RE_1RC0RF_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_08 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0LE_---1LA_1LF1RG_0LA0LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0RE_---1RA_1RF1LG_0RA0RF_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_09 : ~halts (TM_from_str "1RB0RD_1RC0RB_1RD0LA_0LE1LB_1LE0LF_0LG1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1LD0RA_0RE1RB_1RE0RF_0RG1RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LA1LA_1LD0RB_0LE1RF_1LG---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RA1RA_1RD0LB_0RE1LF_1RG---_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4468_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_0LB0LC_1RD1RF_0RA---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_0RB0RC_1LD1LF_0LA---_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD1LC_1RE0LB_0LA0RF_0RE0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD1RC_1LE0RB_0RA0LF_0LE0LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1RE0LF_1LD0RG_0RG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1LD0LB_1LE0RF_1RD0LG_0LG1RD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB---_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB---_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4468_15 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0LB---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RC_0RB---_0LE0LF_1RG0RD_0RG1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_16 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD0RG_1RE0LF_1LF---_0LA0LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD0LG_1LE0RF_1RF---_0RA0RB_0LB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LE_1LD0LE_1LC0RF_---0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA1RE_1RD0RE_1RC0LF_---0LG_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0LE_0RD0RF_1RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LE_0RC0RE_0LD0LF_1LE0LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_19 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_0RE1RC_1LA0LB_1RD0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RB1LD_0LE1LC_1RA0RB_1LD0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_20 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LC0LD_1LA0LA_1RF1RB_0RB0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RC0RD_1RA0RA_1LF1LB_0LB0LG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_21 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RB0LD_0LE0LC_1RA0RG_---1RE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0LB0RD_0RE0RC_1LA0LG_---1LE_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_22 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RF_0LA1LE_0LC1LD_0RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LF_0RA1RE_0RC1RD_0LA1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4468_23 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RE_---1LE_0RF0LE_1LG0RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LE_---1RE_0LF0RE_1RG0LG_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4468_24 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RC_1LE1RD_1RF0LF_1RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LC_1RE1LD_1LF0RF_1LB1RG_---1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
