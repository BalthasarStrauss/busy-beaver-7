(* CTL7D_2514.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2514) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_00 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1LE0LA_1LC0LG_0RA1RF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LF0RD_1RE0RA_1RC0RG_0LA1LF_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_01 : ~halts (TM_from_str "1RB1RC_1LC---_0RG0LD_1LE0LA_0LF0RF_1RG1RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LG0RD_1RE0RA_0RF0LF_1LG1LB_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_02 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LE_1LF0LG_0LA0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RE_1RF0RG_0RA0RD_0RG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_03 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RE0LD_1LE1LD_1RF1RA_0RB0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LE0RD_1RE1RD_1LF1LA_0LB0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1RA_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1LA_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_05 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LB0RA_1LE0RG_0LA0LF_0LD---_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RB0LA_1RE0LG_0RA0RF_0RD---_0RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_06 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LD1LB_1RA0LF_0LA0RF_1LB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0RD1RB_1LA0RF_0RA0LF_1RB1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_07 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RD0LC_1LE0RB_0LB0LF_0LB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LD0RC_1RE0LB_0RB0RF_0RB0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_08 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RE0LD_0LB1LE_1RD0RF_1RG0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LE0RD_0RB1RE_1LD0LF_1LG0RB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_09 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LG_0RB1LC_---0LA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RG_0LB1RC_---0RA_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RD0LC_1LE---_1LF0RF_1LA0RC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LD0RC_1RE---_1RF0LF_1RA0LC_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_12 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_1LF1LE_1RD1LD_1LG0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_1RF1RE_1LD1RD_1RG0RD_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_13 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_0RC0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_0LC0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_14 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_0LA1LD_0RF1RG_---1RA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_0RA1RD_0LF1LG_---1LA_0LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2514_15 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RD_1RF0LE_0LC0LE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LD_1LF0RE_0RC0RE_1LA0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_16 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LB0RE_1RF0LE_1LD0LD_1RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RB0LE_1LF0RE_1RD0RD_1LG0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_17 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_18 : ~halts (TM_from_str "1RB1RD_0LC0RD_0LD1LC_1LE1RE_1RA1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LD_0RD1RC_1RE1LE_1LA1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_19 : ~halts (TM_from_str "1RB1RD_0RC1LC_1LD1RF_1LD0LE_1LA1LF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RC_1RD1LF_1RD0RE_1RA1RF_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_20 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RA_0RB1RC_1LF0LF_1RG0LE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE1LA_0LB1LC_1RF0RF_1LG0RE_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_21 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RA0LB_1RE0RE_1LG0RF_1RC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0LA0RB_1LE0LE_1RG0LF_1LC1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2514_22 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LE1LD_1RA0RE_1LF0LC_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_1RE1RD_1LA0LE_1RF0RC_0LA0RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2514_23 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RG1RE_---0RF_1LF1RA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LG1LE_---0LF_1RF1LA_0RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2514_24 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE0LB_1LF0LD_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_0LE0RB_1RF0RD_1LG---_1RE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
