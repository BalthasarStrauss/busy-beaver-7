(* CTL7D_2856.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2856) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_00 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1LE_1RE---_0LE1RF_1LG0RB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD1RE_1LE---_0RE1LF_1RG0LB_1LD1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_01 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LB0LA_0LD1LF_0RB1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD0LF_1RB0RA_0RD1RF_0LB1LB_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_---0LE_1LF1LF_1LA1LB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_---0RE_1RF1RF_1RA1RB_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RB_0RE1LG_1RF---_0LG0LD_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LB_0LE1RG_1LF---_0RG0RD_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LC0RD_1LA---_1LF0RF_0LG0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RC0LD_1RA---_1RF0LF_0RG0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_05 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RB_1LF1LE_0RC1LA_1LA---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LB_1RF1RE_0LC1RA_1RA---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LD0RF_1RF0LE_1LC0LF_1LA0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RD0LF_1LF0RE_1RC0RF_1RA0LB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0RB0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0LB0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_08 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0RB0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0LB0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_09 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LF_0RE---_1LA0RA_1LG0LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD1RF_0LE---_1RA0LA_1RG0RG_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_10 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RA_0LE0LD_1LA1LC_0RB0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LA_0RE0RD_1RA1RC_0LB0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_12 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1LE0RF_1RD---_1LF1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1RE0LF_1LD---_1RF1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_13 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RF0LD_1LE1LG_1LC---_1LA1RF_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_0LF0RD_1RE1RG_1RC---_1RA1LF_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_14 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RF1LD_0LE0RB_1LB1LG_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LF1RD_0RE0LB_1RB1RG_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2856_15 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD0RA_0LE---_0LG1LF_0RG0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD0LA_0RE---_0RG1RF_0LG0RG_1LG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_16 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0RB_1LE0LD_0RA1LF_1RC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD0LB_1RE0RD_0LA1RF_1LC1RD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_17 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LD_1RA0LC_0RD1RF_1LG0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RD_1LA0RC_0LD1LF_1RG0RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2856_18 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE1LD_0LC1LG_1LA0RF_1LC1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE1RD_0RC1RG_1RA0LF_1RC1LB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_0LE1LG_1LA0LB_1LE0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RE0RD_0RE1RG_1RA0RB_1RE0LA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2856_20 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0RG_1LB1LE_0LC0LF_1LG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0LG_1RB1RE_0RC0RF_1RG---_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2856_21 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0LB_1RA0LC_0LF0RD_1RC1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD0RB_1LA0RC_0RF0LD_1LC1RG_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2856_22 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LC1RD_---0RE_1LF1RG_1LG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_1RC1LD_---0LE_1RF1LG_1RG1RF_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_23 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LE1LD_1RA1LF_---0RD_1LD0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RE1RD_1LA1RF_---0LD_1RD0RG_1RB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2856_24 : ~halts (TM_from_str "1RB0RB_0LC1RF_0LG1LD_1LE1LE_1LF0LC_1RA0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_0RG1RD_1RE1RE_1RF0RC_1LA0RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
