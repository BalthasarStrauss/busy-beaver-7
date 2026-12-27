(* CTL7D_2663.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2663) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RE0LD_1LB0RD_0LF1RF_0RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LE0RD_1RB0LD_0RF1LF_0LA0LC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_01 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RD1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LD1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_03 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LC_1RE0RC_0RA1LF_0LB0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RC_1LE0LC_0LA1RF_0RB0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2663_04 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RE1LD_0RE1LF_1RA0LF_0LE1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LE1RD_0LE1RF_1LA0RF_0RE1LC_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_05 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD1LC_1LE0LD_0RF1RF_1LB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RD1RC_1RE0RD_0LF1LF_1RB1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_07 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RF0LD_0LE0LB_1RA0RF_1LB1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LF0RD_0RE0RB_1LA0LF_1RB1LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_08 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RE0LD_1LB1RC_---0LB_0RA0RC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LE0RD_1RB1LC_---0RB_0LA0LC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_0LE0RB_1LF1RE_0LB0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_0RE0LB_1RF1LE_0RB0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_10 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0LD_0LE1LE_1LF0LB_1RA1LF_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0RD_0RE1RE_1RF0RB_1LA1RF_0LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LD_1RA0LC_1RF---_1RG1RC_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RD_1LA0RC_1LF---_1LG1LC_0RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0RA_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0LA_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD---_1RE0RA_1LF1LE_1LG0LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD---_1LE0LA_1RF1RE_1RG0RB_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_15 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1LE0LE_1RB1LA_0RD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1RE0RE_1LB1RA_0LD1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_16 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LC1LD_1LG0LE_1LF0LA_0LD0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_0RC1RD_1RG0RE_1RF0RA_0RD0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_17 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RD_1LE0LD_1RF0LC_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LD_1RE0RD_1LF0RC_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_18 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD1RA_1RC0LE_1LD0LF_1RF1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD1LA_1LC0RE_1RD0RF_1LF1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_19 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_1RB0LE_1LD0LF_0LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_1LB0RE_1RD0RF_0RE1RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2663_20 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RF_1RA0LE_1RB1LB_1LC0RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0LF_1LA0RE_1LB1RB_1RC0LF_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2663_21 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LA_1LB0LF_1LC0LD_1LE1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1LD0RA_1RB0RF_1RC0RD_1RE1RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
