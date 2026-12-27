(* CTL7D_2594.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2594) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_00 : ~halts (TM_from_str "1RB0LB_0LC1RE_---1LD_1RE0LA_0RF0RD_0LG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_---1RD_1LE0RA_0LF0LD_0RG1LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_01 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1LF_1LE1RF_0RB0LA_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1RF_1RE1LF_0LB0RA_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_02 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD0LA_1RE1LE_1LF0RB_0LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD0RA_1LE1RE_1RF0LB_0RA1RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2594_03 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LA0LC_1RE0RF_1LC1RD_1RG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RA0RC_1LE0LF_1RC1LD_1LG---_1RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_1LE0LE_1RF0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD---_1RE0RE_1LF0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RE_1RE---_0LA1LE_0LD0LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LE_1LE---_0RA1RE_0RD0RG_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_06 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LA---_1LE1RA_1RG0LF_1RE0LE_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RA---_1RE1LA_1LG0RF_1LE0RE_1RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_07 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD1LE_1LE---_0RB0LF_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD1RE_1RE---_0LB0RF_1RG0RC_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_08 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RC1RE_1RF1RG_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB0LD_1LC1LE_1LF1LG_0LB0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_09 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RE1LA_0LA0LB_0RG1RF_0RC---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0LE1RA_0RA0RB_0LG1LF_0LC---_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_10 : ~halts (TM_from_str "1RB0LB_1LC0LF_---1LD_1LE1LD_1RF0LB_0RG0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_---1RD_1RE1RD_1LF0RB_0LG0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LA0RD_---0LE_0RF0LF_1RC1RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RA0LD_---0RE_0LF0RF_1LC1LG_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2594_12 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LD1LB_0LE1RA_1LA1RF_0RG0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RD1RB_0RE1LA_1RA1LF_0LG0LE_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1LA1LC_0RA0RG_0RD1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1RA1RC_0LA0LG_0LD1RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_14 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RD0LC_1LA1RE_0RF---_0RA0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LD0RC_1RA1LE_0LF---_0LA0LG_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_15 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF0LD_1RE1RF_0RB0RA_1LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF0RD_1LE1LF_0LB0LA_1RG0RA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_16 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0RA_0RE0LA_1RC1RB_0RD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0LA_0LE0RA_1LC1LB_0LD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2594_17 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD0RG_0RG0LE_1LF1RF_1LA1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_0RD0LG_0LG0RE_1RF1LF_1RA1LD_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_18 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RA_1LE1LB_1RF0LA_1RG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LA_1RE1RB_1LF0RA_1LG0LF_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_19 : ~halts (TM_from_str "1RB0LB_1RC0LF_0LD0RG_---1RE_1LF1RA_1LB1LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0RD0LG_---1LE_1RF1LA_1RB1RE_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2594_20 : ~halts (TM_from_str "1RB0LB_1RC1LC_0RD1LC_1LE0RA_1LF---_0LG1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_0LD1RC_1RE0LA_1RF---_0RG1RG_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_21 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0LD_1LE0RF_1LF0LG_1LA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RA0RD_1RE0LF_1RF0RG_1RA1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_22 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1LE_0LA0LB_0LA0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE1RE_0RA0RB_0RA0LG_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_23 : ~halts (TM_from_str "1RB0LC_0RC0RD_0LD0LA_1LA1RE_1RF---_1LG1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_0RD0RA_1RA1LE_1LF---_1RG1LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2594_24 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LG_0LE1RA_---0LF_1LG1LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1RG_0RE1LA_---0RF_1RG1RF_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
