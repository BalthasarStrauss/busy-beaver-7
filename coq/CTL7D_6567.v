(* CTL7D_6567.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6567) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0LC_0LB1LF_1LG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LC0RC_0RB1RF_1RG0LA_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_01 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RC0LD_1RE1LF_1RA---_0RB0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LC0RD_1LE1RF_1LA---_0LB0RG_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_02 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_1RA---_1RF0LF_1LE0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LD1RB_1LA---_1LF0RF_1RE0RG_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_03 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RF1LA_---1RC_0RG1LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LF1RA_---1LC_0LG1RF_1LB0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RA1RD_---0LE_1RG1LF_0LB0LA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LA1LD_---0RE_1LG1RF_0RB0RA_1RB1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_05 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LG_0LE1RG_0LF1LE_0RC0LE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RG_0RE1LG_0RF1RE_0LC0RE_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RG_0LB0LD_1RD0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LG_0RB0RD_1LD0RG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0RB_1LE1RG_0LB0LD_1RD---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0LB_1RE1LG_0RB0RD_1LD---_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RC_1RE0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LC_1LE0LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE1LA_---1RC_0RG1LB_1LC0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RE1RA_---1LC_0LG1RB_1RC0RB_0LA1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_10 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE1LD_0LB1RB_0RA---_1LB1RE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE1RD_0RB1LB_0LA---_1RB1LE_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_11 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE1LD_0LB1RB_0RA---_1LB1RE_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE1RD_0RB1LB_0LA---_1RB1LE_1LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_12 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RA_1LE0RG_---0LA_1LG1LB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD0LA_1RE0LG_---0RA_1RG1RB_0LE1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_13 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RF_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6567_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RA1LC_0RE1RD_1RF1RG_0RA---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LE1LD_1LF1LG_0LA---_1LB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_15 : ~halts (TM_from_str "1RB1LB_1LC1RG_0RB1LD_1LE0LC_1RF0RD_---1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0LB1RD_1RE0RC_1LF0LD_---1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_16 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LG_1LE0LE_0LA0RE_0LC---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD0RG_1RE0RE_0RA0LE_0RC---_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6567_17 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD0RF_0RE1RC_1RF1RC_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LD0LF_0LE1LC_1LF1LC_0LB0RG_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LC_0RB1RE_0RF0LA_1LB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RC_0LB1LE_0LF0RA_1RB0LG_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_19 : ~halts (TM_from_str "1RB1LC_0LC1LA_1LE0LD_0RB0RF_1RC1RG_1RE---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_1RE0RD_0LB0LF_1LC1LG_1LE---_0LD0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6567_20 : ~halts (TM_from_str "1RB1LC_1LC---_---0LD_1LE0RF_1RF0LE_1LG0RD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_---0RD_1RE0LF_1LF0RE_1RG0LD_0LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_21 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_0LG1LE_0LF0RD_1LA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_0RG1RE_0RF0LD_1RA0RB_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD0RF_1RF0LE_1LD1LE_---0LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RD0LF_1LF0RE_1RD1RE_---0RB_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6567_23 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RF_1LE---_1RC0LE_0RF0RG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LF_1RE---_1LC0RE_0LF0LG_1LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6567_24 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LE_1LF1RC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RE_1RF1LC_1RE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
