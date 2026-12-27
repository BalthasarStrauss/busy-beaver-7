(* CTL7D_3812.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3812) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LA0LD_1RE0LC_0RF1LF_1RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RA0RD_1LE0RC_0LF1RF_1LA0LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_01 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE0RF_1LF1LE_1RA1RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE0LF_1RF1RE_1LA1LC_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3812_02 : ~halts (TM_from_str "1RB0LA_1RC0RE_0LD0RG_1LA1LD_1LD1RF_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0RD0LG_1RA1RD_1RD1LF_0LA1LF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_03 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD0LG_1RE1LD_0LB0RA_0LC---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD0RG_1LE1RD_0RB0LA_0RC---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_04 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LC0RD_1RF0LE_1LA1RG_1RE1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RC0LD_1LF0RE_1RA1LG_1LE1LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3812_05 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RF_0LE0RB_1LA0RG_0LB1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LF_0RE0LB_1RA0LG_0RB1LC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_06 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD1RG_1LE0RB_0LA1LD_---1LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD1LG_1RE0LB_0RA1RD_---1RG_1LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_07 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RC_0LG1LE_1LB1LF_0RA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LC_0RG1RE_1RB1RF_0LA---_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_08 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RC_0LF1LE_0LB---_0RA1RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LC_0RF1RE_0RB---_0LA1LG_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3812_09 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RF0LD_1LA1RC_1LG0LC_1LC1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_0LF0RD_1RA1LC_1RG0RC_1RC1LF_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_10 : ~halts (TM_from_str "1RB0LB_0LC1RD_---1LA_1LE0LF_1RG0LD_1RG1RF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_---1RA_1RE0RF_1LG0RD_1LG1LF_1RC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3812_11 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD1RE_1LB0RA_1RF---_1RD0RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD1LE_1RB0LA_1LF---_1LD0LG_0LG1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_12 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RG_0LE---_0RA0LF_1RG0LG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD1LG_0RE---_0LA0RF_1LG0RG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_13 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE---_0LA1LF_0LA1LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE---_0RA1RF_0RA1RG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_14 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_0LE1LG_1LF1RE_0LA0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_0RE1RG_1RF1LE_0RA0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_15 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD1RE_1LA0LF_1RB0RC_1LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD1LE_1RA0RF_1LB0LC_1RG0RD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_16 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0RE_1LE0LG_0LA1LE_---0LD_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD0LE_1RE0RG_0RA1RE_---0RD_0LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_17 : ~halts (TM_from_str "1RB0LB_1LC0LA_0LD1LB_1RE1RF_1RF---_1RG0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0RD1RB_1LE1LF_1LF---_1LG0LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_18 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF1RG_1LC1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF1LG_1RC1LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_19 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD1LC_0RE---_1RF1LE_1LA1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD1RC_0LE---_1LF1RE_1RA1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1RE---_1RF1LE_1LC0RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1LE---_1LF1RE_1RC0LB_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_21 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1RB0RC_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1LB0LC_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_22 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG1RD_---1LE_1LF1RF_0LG0RE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG1LD_---1RE_1RF1LF_0RG0LE_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_23 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RD0LC_1LA1RE_0RF---_0RA0RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LD0RC_1RA1LE_0LF---_0LA0LG_0RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3812_24 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LC_1RE0LF_1RF0RB_0RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RC_1LE0RF_1LF0LB_0LA1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
