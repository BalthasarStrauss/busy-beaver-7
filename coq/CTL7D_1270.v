(* CTL7D_1270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_00 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RD1LD_1RA1LF_0LF0RA_1LF1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LD1RD_1LA1RF_0RF0LA_1RF1RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1270_01 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1270_02 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD1RE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_03 : ~halts (TM_from_str "1RB0RE_0LC1RF_---0RD_1LE1RD_1LF1RA_1RC0LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_---0LD_1RE1LD_1RF1LA_1LC0RG_1LF1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LE_1LE0LG_0LF0LD_1RE1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RE_1RE0RG_0RF0RD_1LE1RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1LD_1LE0LC_1RA0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1RD_1RE0RC_1LA0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_06 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD0RA_1LE0LA_0LF1LF_0LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD0LA_1RE0RA_0RF1RF_0RG---_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_07 : ~halts (TM_from_str "1RB0RE_1LC0LA_0RA0LD_1LB0LD_1RC1LF_1RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0LA0RD_1RB0RD_1LC1RF_1LF1LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_08 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE1LD_0LE1LC_0RA1LF_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE1RD_0RE1RC_0LA1RF_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LC_1RF0RG_0RC0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB0RC_1LF0LG_0LC0RC_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LC_1RB1LD_---1LF_0LG0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RC_1LB1RD_---1RF_0RG0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_0LB0LC_1RF0RG_---0RE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_0RB0RC_1LF0LG_---0LE_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC1LF_1RA1RA_1LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC1RF_1LA1LA_1RG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_13 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD1LC_0RE1LF_---1RA_0LC1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD1RC_0LE1RF_---1LA_0RC1RG_0RF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_1LB1LD_0RA1RB_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_1RB1RD_0LA1LB_0LG1LE_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1270_15 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD0LB_1RA1RE_0LF0RB_1RC1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD0RB_1LA1LE_0RF0LB_1LC1RD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD1LD_1RE0LC_1RF0LD_0RA0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD1RD_1LE0RC_1LF0RD_0LA0LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_17 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RF_1RD1LE_0RF1RA_1LG1LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LF_1LD1RE_0LF1LA_1RG1RF_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_18 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LA_1LE1RB_0LF0RF_0LA0LG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD1RA_1RE1LB_0RF0LF_0RA0RG_1LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_19 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD1LB_0RE1LC_1RF---_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_0RD1RB_0LE1RC_1LF---_0LG0RC_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_20 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0LF_1RG1RA_1LB---_0LC1LB_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0RF_1LG1LA_1RB---_0RC1RB_0LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_21 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RG_0LA0RA_1LF0RF_0LB1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD0LG_0RA0LA_1RF0LF_0RB1RE_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_22 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD0LB_0LE1LD_1RF0LC_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD0RB_0RE1RD_1LF0RC_0LG---_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1270_23 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RG_---1RE_0LF1LE_1RA0LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LG_---1LE_0RF1RE_1LA0RC_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1270_24 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0RG_1LE1RB_1RA0LF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD0LG_1RE1LB_1LA0RF_1RE0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
