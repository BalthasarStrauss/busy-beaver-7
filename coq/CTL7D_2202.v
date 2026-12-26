(* CTL7D_2202.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2202) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RD_1RA1LE_1LC1RF_1RA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LD_1LA1RE_1RC1LF_1LA0RG_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RE_1LE0LC_1RF0RF_1LD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LE_1RE0RC_1LF0LF_1RD1LA_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2202_02 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1LE_1LA1LD_---1RF_0LA0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD1RE_1RA1RD_---1LF_0RA0LA_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1LE_1LA1LD_---1RF_1RC0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD1RE_1RA1RD_---1LF_1LC0LA_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2202_04 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD0RA_1RE0LE_1LD0LF_1LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD0LA_1LE0RE_1RD0RF_1RC0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_05 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1LF_0LE---_1LF0LC_1RA1LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1RF_0RE---_1RF0RC_1LA1RE_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_06 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1RA_1LA1LF_0LF1RB_1LD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1LA_1RA1RF_0RF1LB_1RD0LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_07 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD---_1RA1LE_0RA0LF_1LD1LF_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD---_1LA1RE_0LA0RF_1RD1RF_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LC_1LE0LC_1RF0LD_1LB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RC_1RE0RC_1LF0RD_1RB0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2202_09 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LC_1RE1LC_1RA0RF_1LC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RC_1LE1RC_1LA0LF_1RC1RA_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2202_10 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LD_1RA1LC_0LC0LF_1RA---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RD_1LA1RC_0RC0RF_1LA---_0LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2202_11 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LE_1RE0LD_0LF1LA_0RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RE_1LE0RD_0RF1RA_0LA0RC_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_12 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LF_1LA0LE_0RF1RC_1LC0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0RF_1RA0RE_0LF1LC_1RC0LA_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_13 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RF_1LB1LE_1RA0LC_1LC1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0LF_1RB1RE_1LA0RC_1RC1LB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2202_14 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RF_1RA1LB_0RC0LF_0LD1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD0LF_1LA1RB_0LC0RF_0RD1LE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_15 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1LA_1RF0LC_1LC1RA_---1LE_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1RA_1LF0RC_1RC1LA_---1RE_0LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_16 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_1LA0LD_0RF---_0LB1RC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LA_1RA0RD_0LF---_0RB1LC_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_17 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_1LE0LD_1RF0LF_1LD0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LA_1RE0RD_1LF0RF_1RD0LB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_18 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_1LE1LE_1LF0LD_1RC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LA_1RE1RE_1RF0RD_1LC0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_19 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RB_1LE0LE_1LF0LD_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LB_1RE0RE_1RF0RD_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_20 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD0LE_1LC1RA_1LC0LF_1LE1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD0RE_1RC1LA_1RC0RF_1RE1RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_21 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RB_1LE1LD_1RA0LF_---1LG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD1LB_1RE1RD_1LA0RF_---1RG_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_22 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LE_1LA1LE_0LD1LC_1RA---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RE_1RA1RE_0RD1RC_1LA---_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_23 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LE_1RA0LE_0RD1LC_0LD0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RE_1LA0RE_0LD1RC_0RD0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2202_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LE_1RA0LE_0RD1LC_0LD0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RE_1LA0RE_0LD1RC_0RD0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
