(* CTL7D_1164.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1164) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LD_1RA1LF_0RF0RE_0LA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RD_1LA1RF_0LF0LE_0RA0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_0LE0LC_0RB1LD_0RA1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LF0RD_0RE0RC_0LB1RD_0LA1LF_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1164_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_---0LD_1LE0LD_1RB0RE_0RG0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_---0RD_1RE0RD_1LB0LE_0LG0LA_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RE1LD_0RE0LG_---0LF_1RA0LA_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LE1RD_0LE0RG_---0RF_1LA0RA_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RE_1LF0LC_0RF0LD_1RA1LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LE_1RF0RC_0LF0RD_1LA1RD_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_05 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_0LE1LF_0RB0LD_1RC1LD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LA_0RE1RF_0LB0RD_1LC1RD_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_06 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1LC1RE_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1RC1LE_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_07 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE1LG_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE1RG_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_08 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE1RF_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE1LF_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LF_1LE1RF_0LB0LE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0LD0RF_1RE1LF_0RB0RE_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LE_1RF0LC_1LD0RF_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0RE_1LF0RC_1RD0LF_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LA_1LE0RF_1RB0LF_1LE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RA_1RE0LF_1LB0RF_1RE0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_13 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LE_1RF0LC_1LC0LF_0LA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RE_1LF0RC_1RC0RF_0RA0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1164_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1LE_0RG0LC_0RF0RA_---0LG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1RE_0LG0RC_0LF0LA_---0RG_1RC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_15 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD1RC_1RE---_1LB1LA_1LE0LF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD1LC_1LE---_1RB1RA_1RE0RF_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_16 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0LF_1RA0LE_0LC0LD_1RA0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0RF_1LA0RE_0RC0RD_1LA0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_17 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_18 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RC1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LC1LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_19 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE1LG_1RF0RE_1RB1RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---1RD_1LE1RG_1LF0LE_1LB1LG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LE1RD_0RC0RG_1LF0LA_---0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LB_1RE1LD_0LC0LG_1RF0RA_---0RG_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_21 : ~halts (TM_from_str "1RB1LA_0LC1LD_1LA0LB_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1RA0RB_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_22 : ~halts (TM_from_str "1RB1LA_0LC1LG_1RD1LD_1RE1RF_0LF0RC_---0LA_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RG_1LD1RD_1LE1LF_0RF0LC_---0RA_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_23 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_1LF1LC_0RA1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_1RF1RC_0LA1RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1164_24 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD---_1LE1LD_1RB0LF_0RG0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD---_1RE1RD_1LB0RF_0LG0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
