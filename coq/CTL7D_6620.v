(* CTL7D_6620.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6620) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_00 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RA_1LE---_1LF0LF_1LA1LE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LA_1RE---_1RF0RF_1RA1RE_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD0LD_0LE1RF_0RC1RA_1LC---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LD0RD_0RE1LF_0LC1LA_1RC---_1LE1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_02 : ~halts (TM_from_str "1RB0LB_0LC1RA_0LE1LD_1LE0RF_0RF1LA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LA_0RE1RD_1RE0LF_0LF1RA_---1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RD1LC_0RB1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LD1RC_0LB1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_04 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RA1RD_0LE---_0LC1LE_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LA1LD_0RE---_0RC1RE_0LG1LF_1LC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1LC_1LE1RF_1LC1LE_0LE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1RC_1RE1LF_1RC1RE_0RE0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_06 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RA_1RE0RD_0LF---_1LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LA_1LE0LD_0RF---_1RG1RF_0LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1RA1RE_1RF---_0RG0RA_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1LA1LE_1LF---_0LG0LA_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_08 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RE0RD_1LA1LE_0LD0RF_0RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LE0LD_1RA1RE_0RD0LF_0LG---_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_09 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD1LC_0RE0LC_0RF1RE_1RA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RD1RC_0LE0RC_0LF1LE_1LA0LB_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_10 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RB_1LE1RE_1LB1LF_---1LA_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0LB_1RE1LE_1RB1RF_---1RA_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_11 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RA_1RE1LF_1RC0RE_0RG0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LA_1LE1RF_1LC0LE_0LG0RG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_12 : ~halts (TM_from_str "1RB0LC_0RC1RA_0LD1LC_1RE1LD_1RF1RG_0LC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0RD1RC_1LE1RD_1LF1LG_0RC0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LF_1RE0RD_1RF---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RF_1LE0LD_1LF---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE0LG_0RA0RF_1RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RC_1LE0RG_0LA0LF_1LG---_0LC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_15 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_---0RE_1RF1RE_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0RB_---0LE_1LF1LE_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_16 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LA0RB_1RE---_1RF1RG_0RG0RD_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0RA0LB_1LE---_1LF1LG_0LG0LD_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_17 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE0RE_1RA0RA_1LG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE0LE_1LA0LA_1RG1LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_18 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RD1LC_---0LE_1LA0RG_1RE0LE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LD1RC_---0RE_1RA0LG_1LE0RE_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_19 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_0LE0RG_1RF0LD_1RB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_0RE0LG_1LF0RD_1LB1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_20 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RE_0LE1LB_0RA1LF_0LD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LE_0RE1RB_0LA1RF_0RD---_0LC1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_21 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RE_0LE1LG_0RA1LF_0LD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LE_0RE1RG_0LA1RF_0RD---_0LC1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_22 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LG0LD_1LE0LD_1RF1LF_---1RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RG0RD_1RE0RD_1LF1RF_---1LC_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6620_23 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LB_1RE1LA_0RF0RG_1RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA1RB_1LE1RA_0LF0LG_1LB1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6620_24 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_1LF1LE_1LF1LD_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LG_1RF1RE_1RF1RD_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
