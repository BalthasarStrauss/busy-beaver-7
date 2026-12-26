(* CTL7D_1479.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1479) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_00 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LA0LD_1RE1LB_1RA1RF_0LC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1RA0RD_1LE1RB_1LA1LF_0RC0LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_01 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_0RF0RE_0RA1RG_1RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_0LF0LE_0LA1LG_1LE1RB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_02 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA1RE_0RA0RG_1RB1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_1LA1LE_0LA0LG_1LB1RB_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_03 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA1RE_0RC1RG_1LB1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_1LA1LE_0LC1LG_1RB1RB_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_04 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0LB_1RA1RE_0RC1RG_1LB1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0RB_1LA1LE_0LC1LG_1RB1RB_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_05 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD1LB_1LG1RE_1RA0RD_1RE1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD1RB_1RG1LE_1LA0LD_1LE1RB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_06 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RG1LD_1LE0LB_0RB0LE_1RE0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LG1RD_1RE0RB_0LB0RE_1LE0LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_07 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LD0LC_0RE1LF_1RE0RA_0RC0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0RD0RC_0LE1RF_1LE0LA_0LC0RB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_08 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD0LD_1LE0RF_1LF0LB_1RA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LD0RD_1RE0LF_1RF0RB_1LA0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_09 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RE0LD_1LE1LD_1RF1RA_0RB0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LE0RD_1RE1RD_1LF1LA_0LB0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_10 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RF0LD_1LE0LA_0LB0RB_0RA1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LF0RD_1RE0RA_0RB0LB_0LA1RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_11 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_1RE1LG_1RF0RA_---0RC_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_1LE1RG_1LF0LA_---0LC_1LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_12 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA1LD_0LE1LG_1LF---_1RF0RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA1RD_0RE1RG_1RF---_1LF0LG_0LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_0RF0RE_0RA1RF_1RE---_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_0LF0LE_0LA1LF_1LE---_1LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RF0RE_0RA1RG_1LD---_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LF0LE_0LA1LG_1RD---_1LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_15 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD1LB_---1RE_0RF0LA_1RG0RB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD1RB_---1LE_0LF0RA_1LG0LB_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_16 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RF0RD_0RG1LE_1LB0LE_---0RA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LF0LD_0LG1RE_1RB0RE_---0LA_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_17 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LG1LD_1LE0LF_1LF1RE_1LA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RG1RD_1RE0RF_1RF1LE_1RA1RC_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_18 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB1LD_1LE1RD_1LF0LE_0LG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB1RD_1RE1LD_1RF0RE_0RG0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_19 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RD0LB_1LF1LE_1LD0LD_1LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LD0RB_1RF1RE_1RD0RD_1RA1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1479_20 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE0LD_0RB1RE_1RG0LF_1LG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE0RD_0LB1LE_1LG0RF_1RG---_1LD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_21 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE1LD_0LC0RF_1LA1RG_---0LD_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE1RD_0RC0LF_1RA1LG_---0RD_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_22 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE1LD_0LC0RF_1LA1RG_---0LD_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE1RD_0RC0LF_1RA1LG_---0RD_0LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1479_23 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE1RD_---1LE_1RG0LF_1LG1RE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LE1LD_---1RE_1LG0RF_1RG1LE_1LF0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1479_24 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD1RD_1RE1LA_1LF1LG_1RC0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD1LD_1LE1RA_1RF1RG_1LC0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
