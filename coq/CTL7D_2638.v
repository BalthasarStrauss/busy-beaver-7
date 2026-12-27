(* CTL7D_2638.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2638) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1RF_1RG1LB_1RF1LD_1LE0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1LF_1LG1RB_1LF1RD_1RE0LE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_01 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RF_1LB0RE_1RC0LA_0RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LF_1RB0LE_1LC0RA_0LG1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1LA1LF_1RF0LF_1RG0LD_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD---_1RA1RF_1LF0RF_1LG0RD_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RA_1LE1LE_1LA0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD1LA_1RE1RE_1RA0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0LA1LA_1LA0LA_1LF0RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0RA1RA_1RA0RA_1RF0LG_0RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_1LD1LE_1LF0LF_1LA0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD---_1RD1RE_1RF0RF_1RA0LD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RE_1RE1LD_0LF0RA_1RC1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LE_1LE1RD_0RF0LA_1LC1RE_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_---1LE_1LA1LF_0LG1LC_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LA_---1RE_1RA1RF_0RG1RC_1RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_09 : ~halts (TM_from_str "1RB0LF_0LC---_1LD1LD_1RE1LD_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD1RD_1LE1RD_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1LA_0RC1LA_0LA1LE_1LC0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LE1RA_0LC1RA_0RA1RE_1RC0RG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_11 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE1RB_1LB0RA_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE1LB_1RB0LA_1RB1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_12 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0RG_1RE---_1LF1RC_1RE1LA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD0LG_1LE---_1RF1LC_1LE1RA_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2638_13 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD0RD_1RE1RG_1LA1RE_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD0LD_1LE1LG_1RA1LE_1RA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RB_1LE0LD_0RA0LC_1LG---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LB_1RE0RD_0LA0RC_1RG---_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_15 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC0LD_1LF0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC0RD_1RF0RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_16 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LA_1LE0RB_1RB0LD_1RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RA_1RE0LB_1LB0RD_1LA1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_17 : ~halts (TM_from_str "1RB0LF_0RC1LB_0LC1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_0RC1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_18 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RE_1LE0LG_0LA0LF_0RD1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0LE_1RE0RG_0RA0RF_0LD1RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_19 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RA_1RE0LA_1LA1RF_1RG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0RD0LA_1LE0RA_1RA1LF_1LG0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_20 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1RF_1LE1LE_1RA0LD_0RA1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD1LF_1RE1RE_1LA0RD_0LA1RA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_21 : ~halts (TM_from_str "1RB0LF_1LB1LC_0LD1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_0RD1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_22 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LF1RD_0RB1LE_1LA0LC_1RG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1RF1LD_0LB1RE_1RA0RC_1LG1RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2638_23 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RB1LD_1RE1RA_1RA0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LB1RD_1LE1LA_1LA0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2638_24 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD0LB_0RG0RE_0LF---_1RF0RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD0RB_0LG0LE_0RF---_1LF0LC_1LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
