(* CTL7D_2777.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2777) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_1LE0LF_1LF1RE_0RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_1RE0RF_1RF1LE_0LB1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2777_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RA0LD_1RE0LF_1RC---_1LA1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1LA0RD_1LE0RF_1LC---_1RA1RF_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LC_1LA0LG_1RB0RF_1RA---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RC_1RA0RG_1LB0LF_1LA---_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0RC_0LE0LG_1LA---_0RD0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0LC_0RE0RG_1RA---_0LD0RG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_04 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RG_0LE1LD_0LF0RF_1RA1RC_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0RA1LG_0RE1RD_0RF0LF_1LA1LC_0LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_05 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RG_1RE0LA_1RF1RC_1RC1RB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LG_1LE0RA_1LF1LC_1LC1LB_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_06 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LC1RA_---1LE_1RG0LF_0RG1LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RC1LA_---1RE_1LG0RF_0LG1RD_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_07 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RE_1RA0LA_0RF1LA_0LD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LE_1LA0RA_0LF1RA_0RD1LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_08 : ~halts (TM_from_str "1RB0LD_1RC0LE_0RD0LC_1RE1RF_1LC1LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_0LD0RC_1LE1LF_1RC1RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RG_1RF1LE_1LD1LA_1RA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LG_1LF1RE_1RD1RA_1LA0RG_---1LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2777_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1RB1LE_1RF1RG_0RG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1LB1RE_1LF1LG_0LG1RA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LF_1LA0LE_1LB1LD_0RC1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0RF_1RA0RE_1RB1RD_0LC1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RE_1LA0LD_1RF---_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LE_1RA0RD_1LF---_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_13 : ~halts (TM_from_str "1RB0LD_1RC0RD_0RD0LC_1LE0RA_1LF---_1LA0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_0LD0RC_1RE0LA_1RF---_1RA0RG_1RF1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LC_0LC1RD_0RG1RF_1LC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RC_0RC1LD_0LG1LF_1RC0LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_15 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD1RE_1LA0LA_0RF0RA_0RG0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD1LE_1RA0RA_0LF0LA_0LG0LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_16 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0LE_0LC0RE_1LF0RA_0LG---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_1RA0RE_0RC0LE_1RF0LA_0RG---_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_17 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA1RF_1LB1LA_0LG0LF_0RC0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_0RA1LF_1RB1RA_0RG0RF_0LC0RB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2777_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RE_0RB0LA_0LE0RF_1RG---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD1LE_0LB0RA_0RE0LF_1LG---_0RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_19 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RA_1RF1LE_0LG1LA_0LB---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LA_1LF1RE_0RG1RA_0RB---_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_20 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF1RG_0LD0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF1LG_0RD0LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_21 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_1RF1RG_1RB0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_1LF1LG_1LB0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LA_0LF1RC_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_0LE0RA_0RF1LC_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RG_1LC1LA_1LF0RC_0LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LG_1RC1RA_1RF0LC_0RA1RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2777_24 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_1LA0LE_1LD1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LC_1RA0RE_1RD1RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
