(* CTL7D_1478.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1478) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_00 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RE1LD_1LB0LA_0RF1RA_1RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_0LE1RD_1RB0RA_0LF1LA_1LA0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_01 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RE1LD_1LB0LA_0RF1RA_1RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_0LE1RD_1RB0RA_0LF1LA_1LA0LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_02 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RD0LB_1RF1RE_0RC---_1RA0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LD0RB_1LF1LE_0LC---_1LA0RG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_03 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_0LB0LG_1RF0LA_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LE0RD_0RB0RG_1LF0RA_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_04 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RF0LD_1LE0LG_0RB1RA_1RE0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LF0RD_1RE0RG_0LB1LA_1LE0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_05 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RF1LD_1RA0LE_1LG1LA_1RD0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LF1RD_1LA0RE_1RG1RA_1LD0LC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1478_06 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RD1LB_1RF1LE_0RA1RE_---1RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_1LD1RB_1LF1RE_0LA1LE_---1LG_0LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1478_07 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RD1LB_1RF1LE_0RA1RE_---1RG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_1LD1RB_1LF1RE_0LA1LE_---1LG_0LC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1478_08 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RD1LB_1RF1RE_0RA1RE_---1RG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_1LD1RB_1LF1LE_0LA1LE_---1LG_0LC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_09 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LG---_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_12 : ~halts (TM_from_str "1RB1RC_1LC0LE_0LD0LB_0RA0LC_1RG1RF_0RE---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0RD0RB_0LA0RC_1LG1LF_0LE---_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_13 : ~halts (TM_from_str "1RB1RC_1LC0LE_0LD0LC_1RD1LB_1RB1RF_0RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0RD0RC_1LD1RB_1LB1LF_0LG---_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_14 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RB0LD_1LA0LG_0RA1RF_0RE---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LB0RD_1RA0RG_0LA1LF_0LE---_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_15 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD0LD_1RA1LG_---0LF_0LB1RC_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD0RD_1LA1RG_---0RF_0RB1LC_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_16 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RE0RD_---1LE_1LF0LF_0RG0LB_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LE0LD_---1RE_1RF0RF_0LG0RB_1LG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_17 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA1LD_0RE0LC_1RF0LB_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LA1RD_0LE0RC_1LF0RB_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_18 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RB0LD_0LB0LC_0RE1RF_0RG---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LB0RD_0RB0RC_0LE1LF_0LG---_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_19 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RD0LD_0LE0LG_1RE0RF_1RA---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LD0RD_0RE0RG_1LE0LF_1LA---_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_20 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RE0LD_1LB1LB_1LF0RA_---0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LE0RD_1RB1RB_1RF0LA_---0RG_1LC0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_21 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RG0RD_0RE0LD_1LF0RB_1LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LG0LD_0LE0RD_1RF0LB_1RB0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_22 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LE0LD_0LB0LA_1RA0RD_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0RE0RD_0RB0RA_1LA0LD_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_23 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LE0LD_0LB0LA_1RA0RG_0RE1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0RE0RD_0RB0RA_1LA0LG_0LE1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1478_24 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD1LB_1LE1RD_1LG0LA_1LB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0LD1RB_1RE1LD_1RG0RA_1RB0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
