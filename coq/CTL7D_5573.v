(* CTL7D_5573.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5573) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_00 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LD1LC_0RE0LB_1RF0RA_1LC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_1RD1RC_0LE0RB_1LF0LA_1RC0LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_01 : ~halts (TM_from_str "1RB1RE_0RC1LB_0LD0RE_1LD1RA_0RB0RF_0LG0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_0RD0LE_1RD1LA_0LB0LF_0RG0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_02 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RE0LD_0LB1LG_0RA1RF_0RA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LE0RD_0RB1RG_0LA1LF_0LA---_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_03 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RE0LD_0RA0LF_1RA1LG_---1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LE0RD_0LA0RF_1LA1RG_---1RG_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LE0LD_1RA0LC_0LF0RG_0RD0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RE0RD_1LA0RC_0RF0LG_0LD0LF_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RF0LD_0LE0LC_1LA1RB_1RG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0LF0RD_0RE0RC_1RA1LB_1LG---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_06 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RG0RF_---0LD_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD1LA_1RB1RE_0LG0LF_---0RD_1LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_07 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LD1LD_0LE0LG_0RF0RC_1RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RD1RD_0RE0RG_0LF0LC_1LA0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5573_08 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_0RB0LC_0RF0RB_0RG1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_0LB0RC_0LF0LB_0LG1RG_0RA1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LF0LD_1LE1RB_0RB0LC_1RB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RF0RD_1RE1LB_0LB0RC_1LB0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_1LE---_0LC0LE_0RG0LD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_1RE---_0RC0RE_0LG0RD_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_1LE0RG_0LC0LE_1RA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_1RE0LG_0RC0RE_1LA---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1RE0LE_0LB0RF_1RA0LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---0RD_1LE0RE_0RB0LF_1LA0RG_1LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5573_13 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RE0LD_1LC1LD_---0RA_1RA0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LE0RD_1RC1RD_---0LA_1LA0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_14 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RB0LD_0LE0LD_0RF0LA_0RA---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LB0RD_0RE0RD_0LF0RA_0LA---_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_15 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RB_1RC0LE_0LF0LC_0RG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LB_1LC0RE_0RF0RC_0LG1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5573_16 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RG_0LF0LE_1LC1LE_0RF0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LG_0RF0RE_1RC1RE_0LF0LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_17 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LC_1LE0LD_0RF1LC_1RG0RE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RC_1RE0RD_0LF1RC_1LG0LE_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5573_18 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0RA_0LE1RB_1LF1RF_1LA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0LD0LA_0RE1LB_1RF1LF_1RA0RF_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_19 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LC1RD_1RA0LE_---1LF_0RA1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1RC1LD_1LA0RE_---1RF_0LA1RD_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_20 : ~halts (TM_from_str "1RB1RG_0RC1RD_0RD1RA_1LE0RD_1LF1LB_0LE1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0LD1LA_1RE0LD_1RF1RB_0RE1RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_21 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD0LB_0RE1LB_0RF1RD_0RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD0RB_0LE1RB_0LF1LD_0LA1LE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5573_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE1LD_0LC0RB_1RE1LF_---1LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE1RD_0RC0LB_1LE1RF_---1RC_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5573_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RG0LD_0LE1LC_1RF0LG_1RA---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LG0RD_0RE1RC_1LF0RG_1LA---_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
