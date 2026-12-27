(* CTL7D_2544.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2544) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_00 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0LA_1LE1RE_0RG1RA_1LA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0RA_1RE1LE_0LG1LA_1RA1RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_01 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD1RE_0RE1LG_1LA0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1LD1LE_0LE1RG_1RA0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD1RD_1LB0RG_1LA1RE_1RC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD1LD_1RB0LG_1RA1LE_1LC0RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2544_03 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD0RG_0RE---_1LF1RB_0LA0LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RD0LG_0LE---_1RF1LB_0RA0RF_1LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_04 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD1RB_1LE---_1LF0LF_0LA0RE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD1LB_1RE---_1RF0RF_0RA0LE_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_05 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD1RF_1RE0RC_0LA1RB_1LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD1LF_1LE0LC_0RA1LB_1RA0RA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_06 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_1RA0RE_1LA1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_1LA0LE_1RA1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_07 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_0LG1LB_0RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_0RG1RB_0LG0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_---1RD_0LD1RE_1LA1RG_1LA0LA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_---1LD_0RD1LE_1RA1LG_1RA0RA_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0LD0LA_0LG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0RD0RA_0RG---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_0LE---_1LA1RE_0LA0LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_0RE---_1RA1LE_0RA0RG_1LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_11 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LG0LD_1LE1LD_1LA0RB_1LC0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0RG0RD_1RE1RD_1RA0LB_1RC0LC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD1LC_1RA0LE_1LC0LF_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD1RC_1LA0RE_1RC0RF_1RG0LB_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_13 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0LD_1RE0LF_1RC0LD_0LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA0RD_1LE0RF_1LC0RD_0RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_14 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LE0LD_0RE0RB_1RA1RA_---0LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RE0RD_0LE0LB_1LA1LA_---0RG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_15 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB1LE_0LA1RE_1LC0RD_0LA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB1RE_0RA1LE_1RC0LD_0RA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_16 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RA_1RE0RG_1LB1RA_1RC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LA_1LE0LG_1RB1LA_1LC0RA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_17 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RA_0LE---_1LA1LG_0RC0LE_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LA_0RE---_1RA1RG_0LC0RE_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_18 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD0LC_0LE0LA_1LA1RE_0LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD0RC_0RE0RA_1RA1LE_0RG1RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LC_1RA1LE_1RC1LD_---1LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RC_1LA1RE_1LC1RD_---1RG_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2544_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RA_1RE0LF_1RF0RF_1LD0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LA_1LE0RF_1LF0LF_1RD0RA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_21 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RF0RD_1LE1RD_1LA1LA_1RC---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LF0LD_1RE1LD_1RA1RA_1LC---_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_22 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0LA_1LE1RF_1LB1LE_1LA1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD0RA_1RE1LF_1RB1RE_1RA1LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_23 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1RE0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1LE0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2544_24 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD1RD_1LE0RB_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0RD1LD_1RE0LB_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
