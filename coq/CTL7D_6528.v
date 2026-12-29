(* CTL7D_6528.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6528) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LB_0RA1LB_0RF0RG_1RC0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RB_0LA1RB_0LF0LG_1LC0LC_---0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_01 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LA_0LC0LB_1RF---_0RG1LA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RA_0RC0RB_1LF---_0LG1RA_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_03 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RD1LC_0RB1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0LD1RC_0LB1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0RA_1LD1LE_0LF---_1LG0LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0LD0LA_1RD1RE_0RF---_1RG0RA_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_1RB0LA_0LF1RE_0LG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RC0LB_1LB0RA_0RF1LE_0RG1RB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RG_1RB0LE_1LF1LE_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0RD0LG_1LB0RE_1RF1RE_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RG_1LA1LF_---0LD_1RA0LC_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD1LG_1RA1RF_---0RD_1LA0RC_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RG_1LE0RA_1LG1RF_0LC0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LG_1RE0LA_1RG1LF_0RC0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_09 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0LG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6528_10 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0LD_0LE0LC_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0RD_0RE0RC_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6528_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0RF_---0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0LF_---0RG_1RA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6528_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RE0RD_1LA1RC_1RF0RG_1LA1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0LE0LD_1RA1LC_1LF0LG_1RA1LD_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_13 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD0LA_1LF0RE_1LC0RD_1RE0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_0RD0RA_1RF0LE_1RC0LD_1LE0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_1RE0LA_1RF---_0RA1RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RF0RD_1LE0RA_1LF---_0LA1LA_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_15 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RF_1LB0RC_0LD0LB_1RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD0LF_1RB0LC_0RD0RB_1LG1RE_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6528_16 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RA_0LE---_1LB1LF_0LE1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD0LA_0RE---_1RB1RF_0RE1RG_1RF1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6528_17 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RA_0LE1LF_1LB1LD_1LD0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD0LA_0RE1RF_1RB1RD_1RD0RG_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_18 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF1RD_1LA---_0RB1RG_1LE0LF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_1RF1LD_1RA---_0LB1LG_1RE0RF_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_19 : ~halts (TM_from_str "1RB0RB_1LC0LB_0RD0LB_0LA1RE_1RF---_0RG0RC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_0LD0RB_0RA1LE_1LF---_0LG0LC_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_20 : ~halts (TM_from_str "1RB0RB_1LC0LB_0RD0LB_0LA1RE_1RF---_0RG0RC_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_0LD0RB_0RA1LE_1LF---_0LG0LC_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_21 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LD1RA_0LE1LC_1LF---_0LA1LD_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1RD1LA_0RE1RC_1RF---_0RA1RD_0LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_22 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA1LD_1RB0LC_0RG1RF_1RA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA1RD_1LB0RC_0LG1LF_1LA1LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD0LD_1RA0LA_1RD0RF_1RG1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD0RD_1LA0RA_1LD0LF_1LG1LD_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6528_24 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0LF_1LF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0RF_1RF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
