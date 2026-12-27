(* CTL7D_4089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4089) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RD0LC_0RA1LC_1RF1LE_1LG1RC_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LD0RC_0LA1RC_1LF1RE_1RG1LC_0RE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_01 : ~halts (TM_from_str "1RB0RE_1LC---_1RD1LD_1RA0LG_1RA0RF_1LC0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LD1RD_1LA0RG_1LA0LF_1RC0RG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF1LD_1RA1LB_0LD1RA_0LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF1RD_1LA1RB_0RD1LA_0RB1LG_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_03 : ~halts (TM_from_str "1RB0RE_1LC0LF_---0LD_1RE0LD_1LF1RE_0RF1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_---0RD_1LE0RD_1RF1LE_0LF1RG_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA1LD_1LB0LC_0LD0RF_---0RC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA1RD_1RB0RC_0RD0LF_---0LC_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LC_1LE0RB_1RA1RF_1LD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RC_1RE0LB_1LA1LF_1RD1LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LA_1LB1RA_1LG0LF_1LE0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RA_1RB1LA_1RG0RF_1RE0RG_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1RA0LF_0RG1RF_1RD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1LA0RF_0LG1LF_1LD0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LE1LD_1RA0LF_1RG1RF_1RD0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RE1RD_1LA0RF_1LG1LF_1LD0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE1RD_0RG1RC_0LF1LE_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE1LD_0LG1LC_0RF1RE_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1LG_0LC---_1LE1RA_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_1RC1RG_0RC---_1RE1LA_0RB1RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LA0LD_1RA0LF_1LC1RF_0RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RA0RD_1LA0RF_1RC1LF_0LB0RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RD_1RF1RG_1LD0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LD_1LF1LG_1RD0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1LC1RF_0RA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1RC1LF_0LA0RD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_14 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LD1LB_1RA0LG_1RD1RF_---0RD_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1RD1RB_1LA0RG_1LD1LF_---0LD_0LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_15 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE1LD_1LB0LG_1RF0LB_0RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RE1RD_1RB0RG_1LF0RB_0LA0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_16 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LE0LD_0LB0LC_1RA0LF_1RE0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RE0RD_0RB0RC_1LA0RF_1LE0RB_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1LD_1RA1LG_0LF1RF_1RB1LF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1RD_1LA1RG_0RF1LF_1LB1RF_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LG1LD_1LE1RE_1LF0LD_0RB0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RG1RD_1RE1LE_1RF0RD_0LB0RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1LE1LD_1RA1LF_1RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1RE1RD_1LA1RF_1LA1LG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_20 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LB1LC_0RC1RF_1RC---_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_1RB1RC_0LC1LF_1LC---_0RA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_21 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD1RG_1LE1RF_1LB1RA_---1LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD1LG_1RE1LF_1RB1LA_---1RE_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_22 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_---1RE_0RG0RF_1LF1LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_---1LE_0LG0LF_1RF1RB_1LB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4089_23 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB0RG_0RF1LE_1LD0LE_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0RB0LG_0LF1RE_1RD0RE_0LA1LF_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4089_24 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RG_0LA0RA_1LF0RF_0LB1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LG_0RA0LA_1RF0LF_0RB1RE_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
