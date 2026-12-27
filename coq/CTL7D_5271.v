(* CTL7D_5271.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5271) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LD_1LA1LC_0RC1RB_0LG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RD_1RA1RC_0LC1LB_0RG1LC_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_01 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RD_1LA0LE_1RG1LD_---1LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD1LD_1RA0RE_1LG1RD_---1RG_1RE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LA_1RG1RE_---0LC_1RA1LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RA_1LG1LE_---0RC_1LA1RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_03 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA0RC_1LE0RB_---1LF_1RF0LA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RA0LC_1RE0LB_---1RF_1LF0RA_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_04 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1LF_1LE0RB_---1LA_1RD1RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1RF_1RE0LB_---1RA_1LD1LA_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD1LB_1LE1LA_1RF0LD_0RD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD1RB_1RE1RA_1LF0RD_0LD0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_06 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0RD_1RE0LB_0LA0RF_1RC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0LD_1LE0RB_0RA0LF_1LC0LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_07 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LF0LD_1RE1LC_0RB0RB_---0LA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RF0RD_1LE1RC_0LB0LB_---0RA_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_08 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LC0LF_1RA0RB_1LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RC0RF_1LA0LB_1RG0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_09 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1LD_1LF0LD_1RG1RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1RD_1RF0RD_1LG1LB_0RD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_10 : ~halts (TM_from_str "1RB1RA_1LB1RC_1LE0LD_1LF1LC_1RA0RA_0LC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1LC_1RE0RD_1RF1RC_1LA0LA_0RC1RG_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_11 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0LA_1RG1RF_0RD0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0RA_1LG1LF_0LD0LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_12 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE1RB_---1RF_1RG0RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE1LB_---1LF_1LG0LA_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RC1LD_0RA0LE_0LF0LA_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LC1RD_0LA0RE_0RF0RA_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA0LE_1LC0LF_---1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RD1RB_1LA0RE_1RC0RF_---1RG_1RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_15 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LD0LC_0LE0LG_1RE1RF_0RG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RD0RC_0RE0RG_1LE1LF_0LG---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_16 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE1LD_1LC0LC_0RA0LE_---1RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE1RD_1RC0RC_0LA0RE_---1LG_0LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_17 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LD_1LE1LG_---1LF_1RB0LC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD0RD_1RE1RG_---1RF_1LB0RC_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_18 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0RG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_19 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RG_1RA0LE_1LF0LA_0LA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LG_1LA0RE_1RF0RA_0RA0RF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_20 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1RE1RG_1LF1LE_1LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1LE1LG_1RF1RE_1RA0RE_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_21 : ~halts (TM_from_str "1RB1RD_0RC0RA_0RD---_1LD0LE_1LA0LF_1RB1LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0LD---_1RD0RE_1RA0RF_1LB1RG_0RE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_22 : ~halts (TM_from_str "1RB1RD_1LB1RC_1LE1LD_1RF1LE_0RA0LC_---0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1RE1RD_1LF1RE_0LA0RC_---0LG_0RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5271_23 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1LD_1LE0RG_0LC1LB_0RA0RD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LF1RD_1RE0LG_0RC1RB_0LA0LD_1RD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5271_24 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD1LD_0RE0LF_1RB1LB_0LG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD1RD_0LE0RF_1LB1RB_0RG1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
