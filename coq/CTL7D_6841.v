(* CTL7D_6841.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6841) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_00 : ~halts (TM_from_str "1RB0RB_1LC0LE_1RD0LD_0RA0RD_1LE0LF_1LG---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1LD0RD_0LA0LD_1RE0RF_1RG---_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_01 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LD1RA_1LG0LE_1RF0LA_1RC---_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RD1LA_1RG0RE_1LF0RA_1LC---_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_02 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LC1LA_1RE1RD_1LC0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1RC1RA_1LE1LD_1RC0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_03 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LE1LA_1RE1RD_1LC0RF_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1RE1RA_1LE1LD_1RC0LF_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0RD_0RF1RC_0LF1LC_1RG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0LD_0LF1LC_0RF1RC_1LG0RB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6841_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RE0LD_0RB0LC_1RF0RD_0RG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LE0RD_0LB0RC_1LF0LD_0LG---_1RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_06 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD0RA_0LE1LE_1RC0LF_0LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD0LA_0RE1RE_1LC0RF_0RG0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_07 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1LB_0RA0LE_---1LF_1LG1RD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD1RB_0LA0RE_---1RF_1RG1LD_1LG0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_0RB0LF_1RB1RA_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_0LB0RF_1LB1LA_1LG0RA_---0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_09 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RF0LD_1LE1RC_0RA0LE_1RD0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LF0RD_1RE1LC_0LA0RE_1LD0LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_10 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RF_1LA1LE_0RF1LA_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0LF_1RA1RE_0LF1RA_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_11 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD0LA_0RE0LA_0LF0RF_1LB0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD0RA_0LE0RA_0RF0LF_1RB0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD0LF_1RB1LE_1LG1LF_0RA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD0RF_1LB1RE_1RG1RF_0LA1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RA_0LG1LE_---1LF_1RG0LD_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LA_0RG1RE_---1RF_1LG0RD_1RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6841_14 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0RE_1LE0RA_0LG1RF_---1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD0LE_1RE0LA_0RG1LF_---1RG_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6841_15 : ~halts (TM_from_str "1RB0RC_0RC1LD_1RD1RA_1LE1RG_1LB1LF_0LE0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_1LD1LA_1RE1LG_1RB1RF_0RE0LB_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_16 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1LF_0RE0LE_1LE1LA_1RF0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1RF_0LE0RE_1RE1RA_1LF0LG_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_17 : ~halts (TM_from_str "1RB0RC_0RC1RB_0RD1LF_0RE0LE_1LE1LA_1RG0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0LD1RF_0LE0RE_1RE1RA_1LG0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_18 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LB0LD_1LC1LG_1RF0RB_0LC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1RB0RD_1RC1RG_1LF0LB_0RC0LA_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_19 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6841_20 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_0RE1RF_0LB1RE_0LC---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_0LE1LF_0RB1LE_0RC---_0LD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_---0LD_0RA1LF_1RA0RD_1LG1RG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_---0RD_0LA1RF_1LA0LD_1RG1LG_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6841_22 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LB_1LA0LB_0RF1LD_1RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RB_1RA0RB_0LF1RD_1LD0LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_23 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1LE0RA_0LA0LF_0LG1RD_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_1RE0LA_0RA0RF_0RG1LD_0LE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6841_24 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RA_1LB0LA_0LF1RC_---1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1RD1LA_1RB0RA_0RF1LC_---1RG_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
