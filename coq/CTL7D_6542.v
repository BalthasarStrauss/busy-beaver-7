(* CTL7D_6542.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6542) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LF_1RE---_0RF1RF_1RB0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RF_1LE---_0LF1LF_1LB0RG_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LF_1RF0RE_---1RD_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0RF_1LF0LE_---1LD_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB0RC_1RG1RF_0RA---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB0LC_1LG1LF_0LA---_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB1LB_1RG1RF_0RA---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB1RB_1LG1LF_0LA---_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_04 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_0LC1LD_0RF0LF_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_0RC1RD_0LF0RF_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_0RA1RE_0RG0RF_1LB1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RC_0LA1LE_0LG0LF_1RB1RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6542_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RF1LA_0LA0RE_1LE1RC_1RG1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LF1RA_0RA0LE_1RE1LC_1LG1LD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RB0RD_0LD0LE_1LF1LA_0LC---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LB0LD_0RD0RE_1RF1RA_0RC---_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_08 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1LD_0RE0RA_1RA1RF_1RG---_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1RD_0LE0LA_1LA1LF_1LG---_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_09 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1LA_0LB1LE_1LA1LD_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD1RA_0RB1RE_1RA1RD_---0LG_0LA1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_10 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD1LA_1LE---_1LB0LF_1LB1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_0LD1RA_1RE---_1RB0RF_1RB1RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LF_1LE0RA_---0LA_1LC1RD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RF_1RE0LA_---0RA_1RC1LD_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6542_12 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RA1LB_1RE0RC_1LF1LB_---1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_0LA1RB_1LE0LC_1RF1RB_---1LG_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6542_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA0RG_1LA1LD_0RF1RB_1LD0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA0LG_1RA1RD_0LF1LB_1RD0RD_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_14 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RF_1LE1LD_1RF0RB_---0RA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_0RA0LF_1RE1RD_1LF0LB_---0LA_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6542_15 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_0RB0RD_0LA1LF_1LE1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_0LB0LD_0RA1RF_1RE1RG_1RF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_16 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RD1LC_0RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0LD1RC_0LE1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0LB_1LA1LB_0LF---_1LG1RF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0RB_1RA1RB_0RF---_1RG1LF_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE1RE_0LA0RF_1LE---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE1LE_0RA0LF_1RE---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE1RE_0LA0RD_1RB---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE1LE_0RA0LD_1LB---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LE1RE_0LA0RD_1RC1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1RE1LE_0RA0LD_1LC1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6542_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RB_1LA1RE_1LF0LD_---0LG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LB_1RA1LE_1RF0RD_---0RG_0LC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6542_22 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1RG_0LC0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_23 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1LG_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6542_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0RF_---0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0LF_---0RG_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
