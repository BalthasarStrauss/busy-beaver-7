(* CTL7D_5226.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5226) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LG_0RG1RF_0RC---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RG_0LG1LF_0LC---_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB1LE_0RG1RF_0RC---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB1RE_0LG1LF_0LC---_1RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_02 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD1LC_1RA0LE_1LG0RF_1LB0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD1RC_1LA0RE_1RG0LF_1RB0LB_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_03 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1RD_0LB1LD_---0RF_0RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1LD_0RB1RD_---0LF_0LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_04 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1RD_0LB1LD_---0RF_1RG1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1LD_0RB1RD_---0LF_1LG1LA_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_05 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1RD_0LB1LD_---0RF_1RG1RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1LD_0RB1RD_---0LF_1LG1LA_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_06 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RE1RB_0LB1LD_---0RF_0RG1RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LE1LB_0RB1RD_---0LF_0LG1LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_07 : ~halts (TM_from_str "1RB1RE_1LC1LE_0RE1LD_1LB---_1RF0RA_1LA1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_0LE1RD_1RB---_1LF0LA_1RA1RG_1RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5226_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RA0LD_1LC1LE_1RF1LC_---0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LA0RD_1RC1RE_1LF1RC_---0LG_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF1RD_0RA0LE_0RA0LC_1LE1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RF1LD_0LA0RE_0LA0RC_1RE1RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5226_10 : ~halts (TM_from_str "1RB1RE_1RC0LA_0RD0RB_1LE0LG_1LF0LB_---0LD_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_0LD0LB_1RE0RG_1RF0RB_---0RD_1RB1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RA_1LE0LD_1RB0LB_0LG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD0LA_1RE0RD_1LB0RB_0RG1RB_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5226_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0LA_0RE---_1LA0RG_1LB1LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0RA_0LE---_1RA0LG_1RB1RF_0RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5226_13 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD0RB_1RE0RD_1LF0RF_0LA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_0RD0LB_1LE0LD_1RF0LF_0RA0RF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_14 : ~halts (TM_from_str "1RB1RF_0LC---_1RF1LD_1RC1LE_0LD1RA_1LG0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LF1RD_1LC1RE_0RD1LA_1RG0LG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5226_15 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1LC_1LA0LC_1RF1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1RD1RC_1RA0RC_1LF1LE_0LG0LA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_16 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RE_1LC1RF_0LG1LF_0LE1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD0LE_1RC1LF_0RG1RF_0RE1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_17 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LD1RC_0RA1LE_1RA0LB_0RG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RD1LC_0LA1RE_1LA0RB_0LG1LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_18 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_0RD0LE_1RF0LG_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_0LD0RE_1LF0RG_0LA1LF_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_19 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_0RE0LB_1LB---_0RG0RB_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_0LE0RB_1RB---_0LG0LB_1RE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_20 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB---_0RD1LG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB---_0LD1RG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_21 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB---_1LF1RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB---_1RF1LG_0LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB---_1LG1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB---_1RG1LG_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_23 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0LD_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0RD_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5226_24 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
