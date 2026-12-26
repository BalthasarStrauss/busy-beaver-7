(* CTL7D_1309.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1309) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_00 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RF1LD_1RE1LC_0LC1LE_0RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1LF1RD_1LE1RC_0RC1RE_0LG0RE_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_01 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LE0RD_1LB---_0LF0LE_1LA0LB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1RE0LD_1RB---_0RF0RE_1RA0RB_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_02 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LA_1RE0LF_1LF0LE_0RA0LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0RA_1LE0RF_1RF0RE_0LA0RG_0RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_03 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LA_1RE0LF_1LF0LE_0RA1LG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0RA_1LE0RF_1RF0RE_0LA1RG_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_04 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LE_1RE1RA_1LF0RD_1LG1RG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0RE_1LE1LA_1RF0LD_1RG1LG_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_05 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0LA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0RA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_06 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0LA_1RE0LG_0RF0RG_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0RA_1LE0RG_0LF0LG_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_07 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0LD_1RE0LG_0RF0RG_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0RD_1LE0RG_0LF0LG_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_08 : ~halts (TM_from_str "1RB1RA_0RC---_1RD1RF_1RE0RA_1LE0LF_1LG0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD1LF_1LE0LA_1RE0RF_1RG0RF_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_09 : ~halts (TM_from_str "1RB1RA_0RC---_1RD1RF_1RE0RA_1LE1LC_1LG0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD1LF_1LE0LA_1RE1RC_1RG0RF_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_10 : ~halts (TM_from_str "1RB1RA_0RC---_1RD1RF_1RE0RA_1LF1LC_1LG0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD1LF_1LE0LA_1RF1RC_1RG0RF_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_11 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RB_1LE1LD_1LB1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LB_1RE1RD_1RB1RF_0RD0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_12 : ~halts (TM_from_str "1RB1RA_0RC0LB_1LD1LF_0RE---_1LC1RE_1LG0RA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1RD1RF_0LE---_1RC1LE_1RG0LA_1RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_13 : ~halts (TM_from_str "1RB1RA_0RC0LB_1LD1RG_1LE---_1RA0LF_0RD0LE_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1RD1LG_1RE---_1LA0RF_0LD0RE_1LF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_14 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1RG_0LE0RB_0RA1LF_1LE0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1LG_0RE0LB_0LA1RF_1RE0RF_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_15 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1RG_0LE1LC_0RA1LF_1LE0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1LG_0RE1RC_0LA1RF_1RE0RF_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_16 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1RG_1RE0LF_1LD0LB_1LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1LG_1LE0RF_1RD0RB_1RB0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_17 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD0LD_0LE1LB_0RG0RF_1RE---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RC_1LD0RD_0RE1RB_0LG0LF_1LE---_1RC1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_18 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD1RF_1LE1LG_0RF0LE_1LD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RC_1LD1LF_1RE1RG_0LF0RE_1RD0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1309_19 : ~halts (TM_from_str "1RB1RA_0RC0LD_0RD0RA_1RE0LD_1LF0LG_1LB1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_0LD0LA_1LE0RD_1RF0RG_1RB1RE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_20 : ~halts (TM_from_str "1RB1RA_0RC0LD_0RD0RG_1RE1LD_1LB1RF_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_0LD0LG_1LE1RD_1RB1LF_1LA0RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_21 : ~halts (TM_from_str "1RB1RA_0RC0LD_0RD0RG_1RE1LD_1LB1RF_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_0LD0LG_1LE1RD_1RB1LF_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_22 : ~halts (TM_from_str "1RB1RA_0RC0LD_0RD1RF_1LD0LE_0LF1LE_1RG0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_0LD1LF_1RD0RE_0RF1RE_1LG0LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_23 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD---_1LE1LD_1RG1LF_1RA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD---_1RE1RD_1LG1RF_1LA0RF_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1309_24 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RA_1LB0LE_1RG0RF_1LC0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LA_1RB0RE_1LG0LF_1RC0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
