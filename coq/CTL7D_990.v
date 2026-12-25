(* CTL7D_990.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 990) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_00 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RB0RE_1LF0RG_0LD---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LB0LE_1RF0LG_0RD---_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_01 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE1RB_1RG1RF_---0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE1LB_1LG1LF_---0LB_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_02 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LB0RA_0RF0LE_1LD0LG_0LC1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RB0LA_0LF0RE_1RD0RG_0RC1RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_03 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD1LE_1LA1RD_0LF0LA_---0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD1RE_1RA1LD_0RF0RA_---0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_04 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD1LE_1LA1RD_1LF0LA_---1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD1RE_1RA1LD_1RF0RA_---1LG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_05 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD1LE_1LA1RD_1LF0LA_---1RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD1RE_1RA1LD_1RF0RA_---1LG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_06 : ~halts (TM_from_str "1RB1LC_1RC0RE_0RD1LF_0LE---_1LA1RE_0LG0LA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0LD1RF_0RE---_1RA1LE_0RG0RA_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_07 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0RD_---1LC_1RG0LF_0LE1LF_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0LD_---1RC_1LG0RF_0RE1RF_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_08 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0LF_---1LE_1LF1RE_0LG1LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0RF_---1RE_1RF1LE_0RG1RA_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_09 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0LF_---1LE_1LF1RE_1LG1LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0RF_---1RE_1RF1LE_1RG1RA_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_10 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RA_1LF0LC_1LC1RB_1RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LA_1RF0RC_1RC1LB_1LB1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_11 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RD_0RE1LB_0LG0LF_1LE---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LD_0LE1RB_0RG0RF_1RE---_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_12 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RF_0LB1LE_0LG0RC_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LF_0RB1RE_0RG0LC_0LB1RG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_13 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0LD_1RF1LF_0RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0RC_1RA0RD_1LF1RF_0LG---_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_14 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0LD_1RF1RB_0RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0RC_1RA0RD_1LF1LB_0LG---_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_15 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0LG_0LE1RB_1LD0LF_1LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0RG_0RE1LB_1RD0RF_1RC1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_990_16 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LC_1RD1RE_1LA0RA_---0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD0RC_1LD1LE_1RA0LA_---0LG_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_17 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1LA_1RE1LD_---0LC_1RG1RF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD1RA_1LE1RD_---0RC_1LG1LF_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_18 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0LD_0LE0LC_1RA1LG_0RA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA0RD_0RE0RC_1LA1RG_0LA1LB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_19 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_1RE0LB_---0LA_0RG1RB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1RD_1LE0RB_---0RA_0LG1LB_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_990_20 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LF_0RE1LA_0LG1RB_0LA1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RF_0LE1RA_0RG1LB_0RA1RE_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_21 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LG_---0LE_1RF0LE_1LG1RF_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RG_---0RE_1LF0RE_1RG1LF_0LG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_990_22 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LG_1RE1LD_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RG_1LE1RD_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_23 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RF_1LA0LE_0RG0LD_1RB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LF_1RA0RE_0LG0RD_1LB0LE_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_990_24 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RF_1LA0LE_0RG0LD_1RB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LF_1RA0RE_0LG0RD_1LB0LE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
