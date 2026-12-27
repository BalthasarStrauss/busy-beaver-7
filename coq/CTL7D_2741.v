(* CTL7D_2741.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2741) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_00 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RE_0LE1LD_1RF0LF_1RG1LA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LE_0RE1RD_1LF0RF_1LG1RA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RF_1LA1LF_1LG0LA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LF_1RA1RF_1RG0RA_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RA_0RF0LG_1LC1LB_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LA_0LF0RG_1RC1RB_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_03 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1LF_1RE1RG_1LB0LF_0LB1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_0LD1RF_1LE1LG_1RB0RF_0RB1LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LB1RC_1LA1RB_0LB1LF_1LG1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RB1LC_1RA1LB_0RB1RF_1RG1LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG1RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RF1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LF1LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_1RA0RG_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1RC0LC_1LF1LG_0LA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1LC0RC_1RF1RG_0RA1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RA_0LE1RC_1LF0RD_0LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD0LA_0RE1LC_1RF0LD_0RA1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD0RD_1LA0LF_1RC0RD_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD0LD_1RA0RF_1LC0LD_1RD0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LA_1LA0LG_1LD1LC_1RB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD0RA_1RA0RG_1RD1RC_1LB0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2741_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA1LE_1RF1RB_1LB1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LA_0RA1RE_1LF1LB_1RB1LC_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2741_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LG_0RE1RF_0LF0LC_1LA0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RG_0LE1LF_0RF0RC_1RA0LB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_14 : ~halts (TM_from_str "1RB0LE_0RC1LA_0LD1RG_1LA0RA_0LF0LA_1RF0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_0RD1LG_1RA0LA_0RF0RA_1LF0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2741_15 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RF_1LB1RG_1RF0LF_1RA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LF_1RB1LG_1LF0RF_1LA0RE_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_16 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RF_0LB0LF_0RF0LC_1LD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LF_0RB0RF_0LF0RC_1RD0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_17 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE1RF_1RF1LC_1LB---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE1LF_1LF1RC_1RB---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_18 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_0LE1RF_1LB0LD_1LA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LF_0RE1LF_1RB0RD_1RA1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2741_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0LC_1LA1RC_0LF0RA_1LG1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0RC_1RA1LC_0RF0LA_1RG1RD_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_20 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LG_1LA0RF_1LA0LA_1LD1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RG_1RA0LF_1RA0RA_1RD1LB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_21 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LA_0RE0RG_1LF1LA_0LA1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0RA_0LE0LG_1RF1RA_0RA1RF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_22 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LC1LD_1LE---_1LA1LG_0RB0RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RC1RD_1RE---_1RA1RG_0LB0LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2741_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RD_1LA1RD_0RB---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LG_0RA0LD_1RA1LD_0LB---_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2741_24 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1LD_0RA0LC_1LC1RF_1RE0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1RD_0LA0RC_1RC1LF_1LE0LG_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
