(* CTL7D_4229.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4229) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_00 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_0LE1RG_0LE0LA_1LE0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_0RE1LG_0RE0RA_1RE0LF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_01 : ~halts (TM_from_str "1RB1RF_0RC1LB_0LD1LF_1RE0LG_0LC0RD_1RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_0RD1RF_1LE0RG_0RC0LD_1LA0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_02 : ~halts (TM_from_str "1RB1RF_0RC1RE_1RD0LG_1LD0LE_0LA1RA_1LG---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1LD0RG_1RD0RE_0RA1LA_1RG---_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_03 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_0LC0LF_0RA1LF_1RG1LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_0RC0RF_0LA1RF_1LG1RD_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_04 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RA0LD_0LE1RE_1LB0LA_0RC1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LA0RD_0RE1LE_1RB0RA_0LC1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LF1LD_1RE0LC_---1RA_1RG1RE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RF1RD_1LE0RC_---1LA_1LG1LE_1LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE0LE_1RB0LB_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE0RE_1LB0RB_0LG1LD_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4229_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1RD0LE_---1LF_1LG0LB_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1LD0RE_---1RF_1RG0RB_1RC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4229_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE1LC_1RE0LB_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE1RC_1LE0RB_1LG0LB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4229_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_0LE0LC_0LF0LG_1LB0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_0RE0RC_0RF0RG_1RB0LA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4229_10 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LF1LD_1RE1LG_1LB1RE_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RF1RD_1LE1RG_1RB1LE_1RG---_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB1LB_1RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB1RB_1LB1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE0LD_1LB1LF_1RB1RA_0RC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LE0RD_1RB1RF_1LB1LA_0LC0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF0LD_1LA1LC_0RD---_0LF1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF0RD_1RA1RC_0LD---_0RF1LG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4229_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD0LC_1LE1RD_1LB0RF_1LE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LD0RC_1RE1LD_1RB0LF_1RE0LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_15 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_0RE1LF_---0RA_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_0LE1RF_---0LA_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4229_16 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA0RD_0LC1RE_1LB0LB_1RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LA0LD_0RC1LE_1RB0RB_1LG0LA_---1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_17 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RD1LB_0RG0RE_0RF1RD_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LD1RB_0LG0LE_0LF1LD_1RG---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_18 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0LG---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0RG---_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_20 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0RF0LE_0LG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0LF0RE_0RG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB1LF_1LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB1RF_1RG0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA1LG_0RE1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA1RG_0LE1LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1LD_1LC0LC_1LA0RF_1LG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA1RD_1RC0RC_1RA0LF_1RG1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4229_24 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0LF1LE_1LD0LE_0RG1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_0RF1RE_1RD0RE_0LG1LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
