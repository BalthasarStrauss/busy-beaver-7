(* CTL7D_1549.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1549) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_00 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RA_1LE1LF_0LF0LD_0RG0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LA_1RE1RF_0RF0RD_0LG0LG_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_01 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RA_1LE1LF_1RF0LD_0RG0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LA_1RE1RF_1LF0RD_0LG0LG_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_02 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1LB1LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1RB1RE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_03 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1LB1RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1RB1LE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_04 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1RC0LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1LC0RA_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_05 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1RC1LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1LC1RE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_06 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1RC1RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1LC1LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_07 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LA_1RE0RE_1LF1RC_1LG0LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0RA_1LE0LE_1RF1LC_1RG0RF_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_08 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RA_0LE0LF_1RG1LC_0LE1LF_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD0LA_0RE0RF_1LG1RC_0RE1RF_0LG1LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_09 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1LG_0RE1RG_1LF1LE_0LA0LF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD1RG_0LE1LG_1RF1RE_0RA0RF_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_10 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RE_1LE1RG_1LF0LE_0LA1LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD1LE_1RE1LG_1RF0RE_0RA1RC_0LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1549_11 : ~halts (TM_from_str "1RB1RD_0RC0LA_0RD---_1LE0RE_0LF1LF_1RG1LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_0LD---_1RE0LE_0RF1RF_1LG1RE_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1549_12 : ~halts (TM_from_str "1RB1RD_0RC0LA_0RD---_1RE1RG_0LF1LF_1RG1LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_0LD---_1LE1LG_0RF1RF_1LG1RE_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_13 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LC0LD_1RE0LF_0RB0RG_0LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_1RC0RD_1LE0RF_0LB0LG_0RA1RF_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_14 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LC0LD_1RE0LF_0RB0RG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_1RC0RD_1LE0RF_0LB0LG_0RA1RF_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_15 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LC0LD_1RE0LF_0RB0RG_0LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_1RC0RD_1LE0RF_0LB0LG_0RA1RF_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_16 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LC0LD_1RE0LF_0RB1RG_0LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_1RC0RD_1LE0RF_0LB1LG_0RA1RF_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_17 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LC0LD_1RE0LF_0RB1RG_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_1RC0RD_1LE0RF_0LB1LG_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_18 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RC_1LE1RG_1LB0RF_---0LB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RB_1RD1LC_1RE1LG_1RB0LF_---0RB_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_19 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RC_1LE1RG_1LB0RF_---0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RB_1RD1LC_1RE1LG_1RB0LF_---0RB_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_20 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RC_1LE1RG_1LB0RF_---1LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RB_1RD1LC_1RE1LG_1RB0LF_---1RD_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_21 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0LA_1LE0RB_1RA1LF_0LG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD0RA_1RE0LB_1LA1RF_0RG0RC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_22 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_1LE0LF_0LA0LD_1RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LA_1RE0RF_0RA0RD_1LA0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1549_23 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RG_1LB1LE_0RF1LA_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RD_1RA1LG_1RB1RE_0LF1RA_1LA0RD_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1549_24 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA1RG_1RF0LE_1RA1LD_1LB1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RD_1RA1LG_1LF0RE_1LA1RD_1RB1LE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
