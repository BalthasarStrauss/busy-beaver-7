(* CTL7D_1659.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1659) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0LG_0LF1RE_1RD0RE_---1LA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0RA0RG_0RF1LE_1LD0LE_---1RA_0RC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_01 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LD0RE_0LA1LD_---0RF_1LB1RF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_1RD0LE_0RA1RD_---0LF_1RB1LF_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LF_1LC0LD_1RG0RB_0LD0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RF_1RC0RD_1LG0LB_0RD0LB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_0RG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_0LG0RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LC_0LE0LE_1LC0LG_1LF1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RC_0RE0RE_1RC0RG_1RF1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_05 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_0LF0LA_0RG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_0RF0RA_0LG---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD0RA_1LA1LE_0LF1RF_---0LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD0LA_1RA1RE_0RF1LF_---0RA_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_07 : ~halts (TM_from_str "1RB1LE_0LC---_1RA0LD_1RE0LG_1RF0RD_1LC0RC_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LA0RD_1LE0RG_1LF0LD_1RC0LC_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_08 : ~halts (TM_from_str "1RB1LE_0LC0LB_0RE1LD_1RA0LA_1RF0LB_0RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_0LE1RD_1LA0RA_1LF0RB_0LG---_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_09 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LA1RD_1RC0RC_0LF0LB_---0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_1RA1LD_1LC0LC_0RF0RB_---0RG_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_10 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RD1LB_0RA0RE_1RD0LG_1LC1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_1LD1RB_0LA0LE_1LD0RG_1RC1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LD_1LC0RE_1RG0LF_0LA1RD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RD_1RC0LE_1LG0RF_0RA1LD_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA1RG_1LC1LE_0LF0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_0RA1LG_1RC1RE_0RF0RC_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_13 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0LA_1RE0RG_1RF0LC_1LB0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0RA_1LE0LG_1LF0RC_1RB0LE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_14 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0LE_1LC1RE_1RF1LA_0RA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0RE_1RC1LE_1LF1RA_0LA1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_15 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0RC_1LE1RB_1LA1LF_1LG---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD0LC_1RE1LB_1RA1RF_1RG---_0RB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_16 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RA_0LA1RF_1RD0LB_1RG---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LA_0RA1LF_1LD0RB_1LG---_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_17 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA---_1LF1LA_1LC0RB_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA---_1RF1RA_1RC0LB_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_18 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1LF_1LA0RE_0LA1RB_1LF0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1RF_1RA0LE_0RA1LB_1RF0RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1659_19 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA---_1RF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA---_1LF0RA_1LA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LA_0RE1RG_1RF1RC_0LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0RA_0LE1LG_1LF1LC_0RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LE_1LE1LF_1LA0LD_1LA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0RE_1RE1RF_1RA0RD_1RA0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_22 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RD_1LA0RF_1LF0LF_0LA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LD_1RA0LF_1RF0RF_0RA0LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_23 : ~halts (TM_from_str "1RB1LE_0RC1LA_0RD1LC_1LA0LA_1LF0LG_---1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_0LD1RC_1RA0RA_1RF0RG_---1LA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1659_24 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA0RE_0LA0RF_1RG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA0LE_0RA0LF_1LG0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
