(* CTL7D_052.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 52) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_---1RD_1LA0RG_0LF1LE_1RA1LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_---1LD_1RA0LG_0RF1RE_1LA1RE_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_1LA1RF_0LF---_0RD0LC_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RF1LD_1RA1LF_0RF---_0LD0RC_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RF1LA_0LA0RC_0LC1LC_1RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_0LF1RA_0RA0LC_0RC1RC_1LE0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LD1LC_0RA0RF_1LF1RB_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RD1RC_0LA0LF_1RF1LB_1LG0RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LD1LC_0RA0RF_1LF1RC_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RD1RC_0LA0LF_1RF1LC_1LG0RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_052_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RE1LA_0RC0RF_1LF0RG_1RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LE1RA_0LC0LF_1RF0LG_1LB0RA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RD_0LE1LD_0LF0LC_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LD_0RE1RD_0RF0RC_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RD_0LE1RC_0LF0LC_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LD_0RE1LC_0RF0RC_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RD_0LE1RD_0LF0LC_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LD_0RE1LD_0RF0RC_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RG_1RF0LD_1LD1RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LG_1LF0RD_1RD1LA_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_052_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0LG_1LD0RD_1RG0RA_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0RG_1RD0LD_1LG0LA_0LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_1RE0LA_1LD1LC_1RB0RG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_1LE0RA_1RD1RC_1LB0LG_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LC_0LE0RF_1LF1LE_1RG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RC_0RE0LF_1RF1RE_1LG0RA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LF_0LE0RF_1LF1LE_1RG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RF_0RE0LF_1RF1RE_1LG0RA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_052_14 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RA_1RE---_1LB1LF_0LB1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RA_1RD1LA_1LE---_1RB1RF_0RB1LG_1LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_15 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RF_1LE0RF_1LG0LF_1LB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LF_1RE0LF_1RG0RF_1RB1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_16 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RF_1LE0RF_1LG0LF_1LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LF_1RE0LF_1RG0RF_1RB1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_17 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD1RF_1LE0RF_1LG0LF_1LB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD1LF_1RE0LF_1RG0RF_1RB1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_18 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_19 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_0RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_0LC1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_20 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RE_0LA0LB_1RC0RC_1RF0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LE_0RA0RB_1LC0LC_1LF0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_21 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1RG_1LE1LA_0LF0LE_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1LG_1RE1RA_0RF0RE_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_22 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RD_0LA0RG_0LF0RC_1RA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LD_0RA0LG_0RF0LC_1LA1RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RA_1LE1LD_1LG0LF_1LD---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LA_1RE1RD_1RG0RF_1RD---_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_052_24 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RA_1LA---_0LF0LE_1LG0LD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LA_1RA---_0RF0RE_1RG0RD_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
