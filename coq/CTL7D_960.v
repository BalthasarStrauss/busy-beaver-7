(* CTL7D_960.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 960) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_00 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD1RA_1LE0LD_0LF1LG_1RF0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD1LA_1RE0RD_0RF1RG_1LF0LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1LD_1RE1LA_0LF1LE_0RA1LD_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---1RD_1LE1RA_0RF1RE_0LA1RD_0RE1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_960_02 : ~halts (TM_from_str "1RB0LB_0LC1RG_---1LD_1RE1LF_1RD1RA_0LA1LF_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_---1RD_1LE1RF_1LD1LA_0RA1RF_0LD0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_03 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RC_0LA1LE_0RB1LF_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LC_0RA1RE_0LB1RF_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_04 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD0LA_1LE1RD_0LF1LB_1LG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_0LD0RA_1RE1LD_0RF1RB_1RG---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RA_1LE---_0LA1LF_1LD1RC_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LA_1RE---_0RA1RF_1RD1LC_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA0LC_1LE1RE_1RF1RC_1RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA0RC_1RE1LE_1LF1LC_1LG0LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_07 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RG0RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_1LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_1RC0RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE0LC_1RB0LF_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE0RC_1LB0RF_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_10 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1RB0RC_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1LB0LC_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA0LA_0RF0LA_1RG1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_---0RD_1LA0RA_0LF0RA_1LG1RG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0LC_1RE0RF_0RA0RD_1RG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD0RC_1LE0LF_0LA0LD_1LG---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_0RF1LB_0RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_0LF1RB_0LG1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_14 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RE_1RF0LC_0LD---_1RG0RD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LE_1LF0RC_0RD---_1LG0LD_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_15 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LC_1LE0LA_1RF---_0LC0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD1RC_1RE0RA_1LF---_0RC0LG_1LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_16 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LA_1RE0RC_1LF0LB_1LG1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0RA_1LE0LC_1RF0RB_1RG1RC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_17 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RA_0RA0LE_0LD1LD_1RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LA_0LA0RE_0RD1RD_1LG---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_18 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD---_0LE1RA_1LF1LE_0RA0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD---_0RE1LA_1RF1RE_0LA0RG_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_960_19 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LF_0RE1RD_1RA0RF_1LC0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LG_0LD1RF_0LE1LD_1LA0LF_1RC0RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_20 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LF1LD_1RE0LG_---0RC_1LA0RA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RF1RD_1LE0RG_---0LC_1RA0LA_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_960_21 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_0RG1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_0LG1LC_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_22 : ~halts (TM_from_str "1RB0LC_0LC1RD_1RF1LA_1RE---_1LC0RE_0RF1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1LF1RA_1LE---_1RC0LE_0LF1LG_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_960_23 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1LD_0LC1LG_1RF0LF_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA1RD_0RC1RG_1LF0RF_---0LA_1LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_960_24 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LG_1RE0LD_0LC1RF_1RG0RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1RG_1LE0RD_0RC1LF_1LG0LC_0LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
