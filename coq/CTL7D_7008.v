(* CTL7D_7008.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7008) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_00 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RG_0LE0RA_1LB1LF_1RF0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0LG_0RE0LA_1RB1RF_1LF0RB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_01 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD0LF_0RE0LE_1LE1LA_1RG0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD0RF_0LE0RE_1RE1RA_1LG0RB_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_02 : ~halts (TM_from_str "1RB0RC_1LA0LE_1LE0LD_1LC0RB_0RF1RG_---1RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1RE0RD_1RC0LB_0LF1LG_---1LD_0LA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_03 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RA_1LE1RE_0RF0LG_1LD0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0RD1LA_1RE1LE_0LF0RG_1RD0RA_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_04 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RC_1LE1RA_0LA1RF_0LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LC_1RE1LA_0RA1LF_0RD0RF_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_05 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1LC_0RE1LC_1RA1RF_0RE1RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RD1RC_0LE1RC_1LA1LF_0LE1LG_1LD0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LE1LD_1RF0LD_1RD0RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RE1RD_1LF0RD_1LD0LG_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LD_0LE0LB_1RD0RF_1RA---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RD_0RE0RB_1LD0LF_1LA---_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_08 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LC1LD_1RB1RA_---0RF_0RC0LC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RC1RD_1LB1LA_---0LF_0LC0RC_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_09 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD0LB_1LD1LE_1RC1RA_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1LD0RB_1RD1RE_1LC1LA_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_10 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB0RG_1RD0RA_---1RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB0LG_1LD0LA_---1LA_1LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_11 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0RE---_1LF1RF_1LG1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0LE---_1RF1LF_1RG1LE_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_0RD1LF_1RE---_1LF0RF_1RG0LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_0LD1RF_1LE---_1RF0LF_1LG0RF_0RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE0LD_1LB1LD_1RA0RE_0RD0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LE0RD_1RB1RD_1LA0LE_0LD0LC_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_14 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RF_1LE1LD_1RC0LD_1RG1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LF_1RE1RD_1LC0RD_1LG1RG_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_15 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_1RE0RE_1LF1RD_1RA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_1LE0LE_1RF1LD_1LA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_16 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD0LE_1RE---_1RF0LG_1LG0RA_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_0RD0RE_1LE---_1LF0RG_1RG0LA_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_17 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LG_1LE1RG_0RA0LF_0RG1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RG_1RE1LG_0LA0RF_0LG1RD_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_18 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1LE0LC_0LA1RF_0RD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1RE0RC_0RA1LF_0LD0RE_0LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_19 : ~halts (TM_from_str "1RB1LA_0RC0LG_0LD1RC_0RE1RA_1LE1LF_1LB0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_0RD1LC_0LE1LA_1RE1RF_1RB0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_20 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD0LD_0RE0LA_1RF0RG_0LB---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD0RD_0LE0RA_1LF0LG_0RB---_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_21 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD1LD_1LE0LA_0RF0LD_1LC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LG_0RD1RD_1RE0RA_0LF0RD_1RC1LF_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7008_22 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD0LB_1RE0RD_1RF1RC_0RA---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_1LD0RB_1LE0LD_1LF1LC_0LA---_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_23 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LG_0LE---_0LF1LE_0RG0LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RG_0RE---_0RF1RE_0LG0RA_1LA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7008_24 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD0RE_1RA0RF_1LC0LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1LD0LE_1LA0LF_1RC0RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
