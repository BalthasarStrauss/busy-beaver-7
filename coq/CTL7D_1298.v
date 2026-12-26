(* CTL7D_1298.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1298) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_00 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1RE_1RF0LC_0RC1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1LE_1LF0RC_0LC1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_01 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1RE_1RF0LC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1LE_1LF0RC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_02 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RF_1LE---_1LG0LF_0RA1LB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0LF_1RE---_1RG0RF_0LA1RB_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_03 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RF_1LE1RG_1LB0LB_1RC---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0LF_1RE1LG_1RB0RB_1LC---_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RF_0RE---_1LB0LC_1LG0RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LF_0LE---_1RB0RC_1RG0LA_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_05 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD---_1RE1LF_1LD0RG_0LA0LB_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD---_1LE1RF_1RD0LG_0RA0RB_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1298_06 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD0LE_1RE1RG_1LC0RA_---1LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD0RE_1LE1LG_1RC0LA_---1RE_1RA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_07 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD1RD_1LE0RE_0LB0LA_---1LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD1LD_1RE0LE_0RB0RA_---1RG_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_08 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1RA_1LE0LD_0RB1LE_1RE---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1LA_1RE0RD_0LB1RE_1LE---_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_09 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1RA_1LE0LD_0RB1LE_1RE---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1LA_1RE0RD_0LB1RE_1LE---_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_10 : ~halts (TM_from_str "1RB1LG_1RC0LF_1RD0RA_1RE0LG_1LF---_1RG1LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1LD0LA_1LE0RG_1RF---_1LG1RF_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1298_11 : ~halts (TM_from_str "1RB1LG_1RC0LF_1RD0RB_1RE1RA_1RF---_1LB1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1LD0LB_1LE1LA_1LF---_1RB1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_12 : ~halts (TM_from_str "1RB1LG_1RC0LF_1RD0RF_1LE0RE_---1RF_1RB0LA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1LD0LF_1RE0LE_---1LF_1LB0RA_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_13 : ~halts (TM_from_str "1RB1LG_1RC0LF_1RD1RA_1RE0RC_1LB1RA_0LA1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1LD1LA_1LE0LC_1RB1LA_0RA1RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_14 : ~halts (TM_from_str "1RB1LG_1RC0LG_1LD0LD_0LE1RE_1LG0LF_---1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1RD0RD_0RE1LE_1RG0RF_---1RC_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_15 : ~halts (TM_from_str "1RB1LG_1RC0LG_1LD0RG_1LA1LE_---1LF_0RB0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1RD0LG_1RA1RE_---1RF_0LB0RD_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_16 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD0RB_1LE---_0LF0LE_1RF0RB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1LD0LB_1RE---_0RF0RE_1LF0LB_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_17 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_18 : ~halts (TM_from_str "1RB1LG_1RC0LG_1RD1RF_0RE---_1LB1LA_1LE0RB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1LD1LF_0LE---_1RB1RA_1RE0LB_0LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_19 : ~halts (TM_from_str "1RB1LG_1RC0RA_0LC1RD_1RE0RB_1LF0LF_---0LA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_0RC1LD_1LE0LB_1RF0RF_---0RA_1RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_20 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RA_---0LE_0LC0LF_1LA0LE_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LA_---0RE_0RC0RF_1RA0RE_0LE1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_21 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RC_0LF1LE_1LB0LA_0RB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LC_0RF1RE_1RB0RA_0LB0RD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1298_22 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RC_0LG0LE_1LG0LF_1LA---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LC_0RG0RE_1RG0RF_1RA---_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1298_23 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1LE_0LF0LC_1LC0LB_1LA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1RE_0RF0RC_1RC0RB_1RA1LE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1298_24 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RE_1LE0LE_0RF0LD_1LA1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LE_1RE0RE_0LF0RD_1RA1LA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
