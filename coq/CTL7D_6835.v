(* CTL7D_6835.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6835) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6835_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RG_1RE0LD_1RA0RF_1LC0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LG_1LE0RD_1LA0LF_1RC0RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1RE---_1LF1LE_1LA1RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1LE---_1RF1RE_1RA1LF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RF_1LE---_0LA1LE_1LA1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0LF_1RE---_0RA1RE_1RA1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RF_1LE0LB_1LA1LD_1RG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD1LF_1RE0RB_1RA1RD_1LG1LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD1LE_1LD1LA_1RA0LF_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD1RE_1RD1RA_1LA0RF_1LG1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6835_05 : ~halts (TM_from_str "1RB0LE_0RC1RC_0RD1RF_1LE---_1LA0LC_1LE1RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_0LD1LF_1RE---_1RA0RC_1RE1LG_1LC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_06 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RG_1LE1RF_1LA1LE_1RB0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0LG_1RE1LF_1RA1RE_1LB0LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_07 : ~halts (TM_from_str "1RB0LE_1LB1LC_1RD1RF_0RB0LE_0LD1RF_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1RC_1LD1LF_0LB0RE_0RD1LF_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_08 : ~halts (TM_from_str "1RB0LE_1LC---_0RG0RD_1RE1RD_0LA1RF_1LA0RC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LG0LD_1LE1LD_0RA1LF_1RA0LC_0LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_09 : ~halts (TM_from_str "1RB0LE_1LC0LC_1LD0LB_0RA1RD_1RE1RF_0RF1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1RD0RB_0LA1LD_1LE1LF_0LF1LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6835_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE1LD_1LB1RG_1RF0RB_1RA---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LE1RD_1RB1LG_1LF0LB_1LA---_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6835_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LC_1RF1LE_1RG1LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_---0RD_1RE0RC_1LF1RE_1LG1RA_1LA0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_1LC0RG_1LA1LG_1RA1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LA0RD_1RC0LG_1RA1RG_1LA1LC_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0RD_1LF1LE_1LC---_1RB0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0LD_1RF1RE_1RC---_1LB0LG_1LC0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_16 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1LD_1RA0LF_---1RD_0LC1LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1RD_1LA0RF_---1LD_0RC1RB_0RG1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_17 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD0LC_1LA0RB_1RE1LF_---0LB_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD0RC_1RA0LB_1LE1RF_---0RB_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_18 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0RD_1LE1RC_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0LD_1RE1LC_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_19 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_1LE1RC_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_1RE1LC_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1RB_1LE1RC_1LF1LA_0LG0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1LB_1RE1LC_1RF1RA_0RG0LD_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_21 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RB0LD_1LE1RC_1LC0LE_0RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LB0RD_1RE1LC_1RC0RE_0LA1LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_22 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0RD_1LE1RC_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD0LD_1RE1LC_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6835_23 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD1RE_1LA1RB_0LA0RF_1RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD1LE_1RA1LB_0RA0LF_1LD0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6835_24 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_1RD1LB_0LB1LA_0RF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_1LD1RB_0RB1RA_0LF1LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
