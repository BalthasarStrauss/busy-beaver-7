(* CTL7D_743.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 743) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_743_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LB_1RE0LC_1RA0LD_0RE---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RB_1LE0RC_1LA0RD_0LE---_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_743_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_0RE1LB_0RF---_1RC1RF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_0LE1RB_0LF---_1LC1LF_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_0RE1LC_1RE0LA_1RA1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_0LE1RC_1LE0RA_1LA1RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE1RB_1LF---_1RA1LF_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE1LB_1RF---_1LA1RF_0LF1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD1LC_1RE1LB_1LA1RE_---0RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD1RC_1LE1RB_1RA1LE_---0LE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE1LD_0LC1LF_0RF---_1RA0LB_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RE1RD_0RC1RF_0LF---_1LA0RB_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LF0LD_1LE0RE_0LB1RF_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RF0RD_1RE0LE_0RB1LF_1LA0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LF0LD_1LE1LC_0RD1RE_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RF0RD_1RE1RC_0LD1LE_1LA0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LF0LD_1LE1LD_1LC---_0RA1RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RF0RD_1RE1RD_1RC---_0LA1LB_0RG1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RC0LD_1LE1LB_1LF0LB_1RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0LC0RD_1RE1RB_1RF0RB_1LG---_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LB1LD_1LE1LC_1RA0LE_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RB1RD_1RE1RC_1LA0RE_0LA1LF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LB_1LE0LA_1RA---_1RA1RG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RB_1RE0RA_1LA---_1LA1LG_1RD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LB_1LE0LA_1RA---_1RA1RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RB_1RE0RA_1LA---_1LA1LG_1RG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LB_1LE1RC_1RA---_1RA1RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RB_1RE1LC_1LA---_1LA1LG_1RG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0LF0LE_1RF1LF_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0RF0RE_1LF1RF_1LA0RD_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_15 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0LF0LE_1RG1LF_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0RF0RE_1LG1RF_1LA0RD_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_16 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LB0LF_1RA---_0RC0LD_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_1RB0RF_1LA---_0LC0RD_1RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_17 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LF0LD_1RE0LC_1LD1LB_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RF0RD_1LE0RC_1RD1RB_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_18 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LC_1LE0LB_0RD---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1RD_0LE0RC_1RE0RB_0LD---_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_19 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LC_1LF0LB_0RD---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1RD_0LE0RC_1RF0RB_0LD---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_743_20 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RB1LD_1LE---_0LF0LC_1LA0LG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LB1RD_1RE---_0RF0RC_1RA0RG_0LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_21 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RC1LD_0LB1LE_1RA0LC_---0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LC1RD_0RB1RE_1LA0RC_---0LA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_22 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_23 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_743_24 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LB1LC_0RA1RE_0LC0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LE1RD_0RB1RC_0LA1LE_0RC0RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
