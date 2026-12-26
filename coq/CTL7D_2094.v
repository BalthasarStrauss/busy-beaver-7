(* CTL7D_2094.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2094) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0LB_0RE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0RB_0LE0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_01 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0LB_1RD0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0RB_1LD0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_02 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0RB_0RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0LB_0LC0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_03 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0RB_0RC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0LB_0LC0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_04 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0RC_0RC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0LC_0LC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_05 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0RC_1RB0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0LC_1LB0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_06 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RC0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LC0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_07 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LC0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_08 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LC0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_09 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LC0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_10 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RC0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LC0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2094_11 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RE1RD_0RA1LE_0LF0RB_1LG---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LE1LD_0LA1RE_0RF0LB_1RG---_1LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_12 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LB0LD_0LE0LC_1LF---_0RA1LD_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RB0RD_0RE0RC_1RF---_0LA1RD_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_13 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LD1LB_1RB0LE_0LB1RF_---0RA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RD1RB_1LB0RE_0RB1LF_---0LA_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_14 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0LD_0RE0LF_1RF1LE_1LD0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LA0RD_0LE0RF_1LF1RE_1RD0RA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_15 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0RD_0RF1LA_0RD1LD_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LA0LD_0LF1RA_0LD1RD_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_16 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0RD_0RF1LA_1LD0RB_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LA0LD_0LF1RA_1RD0LB_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_17 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0RD_0RF1LA_1LD1LD_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LA0LD_0LF1RA_1RD1RD_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_18 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LB_1RF0RA_0RC0LC_1LB1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RB_1LF0LA_0LC0RC_1RB1LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_19 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LB_1RF0RA_0RC0LC_1LB1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RB_1LF0LA_0LC0RC_1RB1LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2094_20 : ~halts (TM_from_str "1RB1RG_1LC1LF_---1RD_0RG0LE_1RF1LE_1RA0LB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_---1LD_0LG0RE_1LF1RE_1LA0RB_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_21 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LD0RD_1LA0RE_1LF---_0LB0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0RD0LD_1RA0LE_1RF---_0RB0LA_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_22 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LD0RD_1RA0RE_1LF---_0LB0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0RD0LD_1LA0LE_1RF---_0RB0LA_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_23 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LD0RD_1RG0RE_1LF---_0LB0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0RD0LD_1LG0LE_1RF---_0RB0LA_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2094_24 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA1RD_---1RE_1LB0RB_1RE0LB_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LA1LD_---1LE_1RB0LB_1LE0RB_0LC1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
