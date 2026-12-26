(* CTL7D_1636.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1636) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LE_1LA0RG_1LD1LB_1LE0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RE_1RA0LG_1RD1RB_1RE0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RB1LA_1RF0LA_1RB---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LB1RA_1LF0RA_1LB---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1636_02 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1RF_1RG0LE_1RB1LE_0LF0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1LF_1LG0RE_1LB1RE_0RF0LD_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0LC_1LA0RG_0RB0RF_0LG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0RC_1RA0LG_0LB0LF_0RG---_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1636_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RD_1LF1LE_1LD0RA_1LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LD_1RF1RE_1RD0LA_1RG1RA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_05 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD1RF_0LE0LA_1RA0LA_0LF0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD1LF_0RE0RA_1LA0RA_0RF0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LD_0LE1RG_1RC1LA_0LC0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RD_0RE1LG_1LC1RA_0RC0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RD_0LA0LE_0RA1LD_0RG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LD_0RA0RE_0LA1RD_0LG---_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LE1LG_1LA0LE_0RA1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RE1RG_1RA0RE_0LA1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1LE1RA_0LF0RE_1LA0RD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1RE1LA_0RF0LE_1RA0LD_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_0RE1LD_1RB0LF_1LB1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LA_0LE1RD_1LB0RF_1RB1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RB_1LE0RD_1LA1LD_0LG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1LB_1RE0LD_1RA1RD_0RG---_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_12 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_---0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_---0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LA_1RE0RA_1LF0RG_1LC0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RA_1LE0LA_1RF0LG_1RC0RC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1636_14 : ~halts (TM_from_str "1RB0LF_0LC0LB_1RE1RD_0RC---_1LA0RG_1RC0RE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RB_1LE1LD_0LC---_1RA0LG_1LC0LE_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_15 : ~halts (TM_from_str "1RB0LF_0LC0LG_0LD1LB_1RE1RD_0RF---_1RB1RF_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RG_0RD1RB_1LE1LD_0LF---_1LB1LF_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_16 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1LC1RE_1RC0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1RC1LE_1LC0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_17 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0RG_1LF1LC_0RB0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0LG_1RF1RC_0LB0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_18 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF0RD_1RE1LF_0LD0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF0LD_1LE1RF_0RD0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_19 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_0RE1RE_1LF1RB_1LA0LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_0LE1LE_1RF1LB_1RA0RG_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_20 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RD1LC_1LE0RC_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1LD1RC_1RE0LC_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_21 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LF_0RE1RG_1LE0RA_0LA1LF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RF_0LE1LG_1RE0LA_0RA1RF_0LD1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_22 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LC_1RE1LA_1LC0LG_1RD0LD_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RC_1LE1RA_1RC0RG_1LD0RD_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_23 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1RE1LF_1LC0LA_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1LE1RF_1RC0RA_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1636_24 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_1LE0RE_0LF1RG_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LC_1RE0LE_0RF1LG_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
