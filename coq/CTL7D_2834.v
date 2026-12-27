(* CTL7D_2834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_00 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LD0RA_0RE0LA_1RC1RF_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_1RD0LA_0LE0RA_1LC1LF_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_01 : ~halts (TM_from_str "1RB1LG_0LB1RC_1LD1RF_1RE0LD_0RF---_1RA1RD_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_1RD1LF_1LE0RD_0LF---_1LA1LD_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_02 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RF0LD_0RE0LA_1RC0LD_1LD0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LF0RD_0LE0RA_1LC0RD_1RD0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_03 : ~halts (TM_from_str "1RB1LG_1LC---_1LA0LD_1RE0RG_0RF1LC_1LG1RF_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RA0RD_1LE0LG_0LF1RC_1RG1LF_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_04 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RD1LA_---0RE_0RF0LA_0LB1RE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LD1RA_---0LE_0LF0RA_0RB1LE_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_05 : ~halts (TM_from_str "1RB1LG_1LC0LD_---1LD_1RE0LA_1RA0RF_1RB1RE_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---1RD_1LE0RA_1LA0LF_1LB1LE_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2834_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF1LA_---1RE_0RC0RA_1RB0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RF1RA_---1LE_0LC0LA_1LB0RA_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_07 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RA1LD_0LE1RB_1RF0LA_0RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1LA1RD_0RE1LB_1LF0RA_0LF0LC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2834_08 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RE0LA_0RF0RG_0RB1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1LE0RA_0LF0LG_0LB1LF_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_09 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LA_1LE0RD_0RC0LF_0RG1LE_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RA_1RE0LD_0LC0RF_0LG1RE_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_10 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0RF_1LE0RG_---0LF_1RA1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0LF_1RE0LG_---0RF_1LA1RF_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_11 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LC_0RE1RB_0LF---_1LG1RA_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RC_0LE1LB_0RF---_1RG1LA_0RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_12 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD1LC_1LA0LE_---1LF_1LA0RC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD1RC_1RA0RE_---1RF_1RA0LC_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD1RD_1LE0RE_0LB0LA_0LE---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0LD1LD_1RE0LE_0RB0RA_0RE---_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_14 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RD1LB_0LE0RF_1LF1LE_1RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LD1RB_0RE0LF_1RF1RE_1LA0LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_15 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LA1RE_0LA1LD_---1RF_1RC0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RA1LE_0RA1RD_---1LF_1LC0RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_16 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD0RE_0LE0RA_1RF0LE_1RC---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1RD0LE_0RE0LA_1LF0RE_1LC---_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2834_17 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RF0RE_---0LC_0RC1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LF0LE_---0RC_0LC1LG_1RA1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_18 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LG_0LF0LE_1RF0RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1RE1RG_0RF0RE_1LF0LA_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_19 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1RA0RE_0RF0LB_1RA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1LA0LE_0LF0RB_1LA0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_20 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LC1LE_0LD0LF_1LB0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RC1RE_0RD0RF_1RB0RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_0RD0LE_1LF0LG_1RA---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_0LD0RE_1RF0RG_1LA---_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2834_22 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RA0LD_0LE0LC_1RF1RA_0RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LA0RD_0RE0RC_1LF1LA_0LG---_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_23 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RC1LD_1LE0RF_1LF1LF_1LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LC1RD_1RE0LF_1RF1RF_1RG0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2834_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA0LC_0RE0LC_0RB0RF_0LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA0RC_0LE0RC_0LB0LF_0RG0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
