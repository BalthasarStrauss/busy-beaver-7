(* CTL7D_2341.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2341) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_00 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RG_1LE0LE_1RB0LD_1LF0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LG_1RE0RE_1LB0RD_1RF0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_01 : ~halts (TM_from_str "1RB1RB_1LC0LA_---0LD_0LE1LB_1RF1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RA_---0RD_0RE1RB_1LF1RE_0LG1LF_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_02 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RE1LD_0LB1LG_---0RF_1LC1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RB_1LE1RD_0RB1RG_---0LF_1RC1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2341_03 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LF0RD_1RF1LE_0LD0LA_0RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RF0LD_1LF1RE_0RD0RA_0LG0RD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_04 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD0LB_1RA0RC_1LF1RG_0LC---_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD0RB_1LA0LC_1RF1LG_0RC---_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_05 : ~halts (TM_from_str "1RB1RB_1LC1LB_0RE0LD_1LA0LG_1RF1LE_1LA0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RB_0LE0RD_1RA0RG_1LF1RE_1RA0LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_06 : ~halts (TM_from_str "1RB1RB_1LC1RA_0LE1LD_1LE1LE_0LF0LC_0RG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_0RE1RD_1RE1RE_0RF0RC_0LG1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2341_07 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RG_1RE1RB_1LF1LB_1RF1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LG_1LE1LB_1RF1RB_1LF1RA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2341_08 : ~halts (TM_from_str "1RB1RB_1RC1RB_1RD0LE_1LC1RF_1LB1LC_0RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1LD0RE_1RC1LF_1RB1RC_0LG---_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_09 : ~halts (TM_from_str "1RB1RC_0LB1LA_0RG0RD_1LE1RA_1LF1LA_0RD0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB1RA_0LG0LD_1RE1LA_1RF1RA_0LD0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_10 : ~halts (TM_from_str "1RB1RC_0LC---_0RA1RD_1LE0LA_1LC1LF_0LE0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LA1LD_1RE0RA_1RC1RF_0RE0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_11 : ~halts (TM_from_str "1RB1RC_0LC---_1RD0RC_0LE0RE_1RG0LF_1LE1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LD0LC_0RE0LE_1LG0RF_1RE1RF_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_12 : ~halts (TM_from_str "1RB1RC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_13 : ~halts (TM_from_str "1RB1RC_1LA1LB_0RD1RD_1RE1RA_1LF---_1LG0LF_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_0LD1LD_1LE1LA_1RF---_1RG0RF_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_14 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RG1LD_---0LE_0LF1LE_1LC1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LA_0LG1RD_---0RE_0RF1RE_1RC1RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_15 : ~halts (TM_from_str "1RB1RC_1LB0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_16 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1LE1LC_0RE0LF_0LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1RE1RC_0LE0RF_0RG---_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_17 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RG1LD_1LE0LB_0RB0LE_1RE1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LG1RD_1RE0RB_0LB0RE_1LE1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_18 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LG1LD_1LE0LF_1LF1RE_1LA1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RG1RD_1RE0RF_1RF1LE_1RA1RC_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1LE1LG_1RA0LB_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1RE1RG_1LA0RB_1LG---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_20 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RF0RD_---1RE_1LB0LB_1LB1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1LF0LD_---1LE_1RB0RB_1RB1LG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_21 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD1RA_1LE1RF_1LC0LE_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1LD1LA_1RE1LF_1RC0RE_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_22 : ~halts (TM_from_str "1RB1RC_1LC1RA_---0RD_1RB0LE_1LD1LF_0LG1LE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_---0LD_1LB0RE_1RD1RF_0RG1RE_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_23 : ~halts (TM_from_str "1RB1RC_1LC1RA_0LF0LD_1LA0LE_0LB0LC_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0RF0RD_1RA0RE_0RB0RC_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2341_24 : ~halts (TM_from_str "1RB1RC_1RC---_0RD1LD_1LE1RF_1LC1LG_0LA1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD1RD_1RE1LF_1RC1RG_0RA1LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
