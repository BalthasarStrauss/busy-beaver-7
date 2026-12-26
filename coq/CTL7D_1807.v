(* CTL7D_1807.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1807) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1807_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1LD_0LC1LG_1RF0LF_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RA1RD_0RC1RG_1LF0RF_---0LA_1LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_01 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD---_1LA1LD_1LG0RF_1RG1RE_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD---_1RA1RD_1RG0LF_1LG1LE_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1807_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RF_1RE0LD_1RF1RG_1LA0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LF_1LE0RD_1LF1LG_1RA0LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1RF0RG_1RB0RF_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE---_1LF0LG_1LB0LF_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LF_1LA1LE_1LG1LC_1RD1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RF_1RA1RE_1RG1RC_1LD1LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_05 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0LB_1LE0RF_0LA1LG_1LD1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0LD0RB_1RE0LF_0RA1RG_1RD1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RB1RE_0LB1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LB1LE_0RB1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1LA0RA_1RG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE1RC_1RA0LA_1LG0RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LC_1RE0LD_1RE0RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RC_1LE0RD_1LE0LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_09 : ~halts (TM_from_str "1RB0LD_0LC0LB_1LD1RC_1RF1LE_1LA0RD_0RG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RB_1RD1LC_1LF1RE_1RA0LD_0LG0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_10 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LG1LD_1LA0LC_1RA0RF_1RE---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0RG1RD_1RA0RC_1LA0LF_1LE---_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_11 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA1LD_0LC1LC_0RF1RG_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RA1RD_0RC1RC_0LF1LG_---1LG_0LB1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_12 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RA1LC_0LE1LD_1RF1LE_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LA1RC_0RE1RD_1LF1RE_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_13 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RD_1RE1LG_1LF1RA_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0RD1LD_1LE1RG_1RF1LA_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_14 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1RG_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_15 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RG0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_16 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LB1RD_1RE1LG_1LF1RB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RB1LD_1LE1RG_1RF1LB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_17 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LB1RD_1RE1LG_1LF0LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RB1LD_1LE1RG_1RF0RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1807_18 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD0RE_1LE0RG_1LA1LF_1RC1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_0LD0LE_1RE0LG_1RA1RF_1LC1RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_19 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LB1RD_1RE1LG_1LF1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RB1LD_1LE1RG_1RF1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_20 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RG_1LA0LA_1RB1RF_0LG0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LG_1RA0RA_1LB1LF_0RG0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1807_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA1RG_1RF1LD_---0RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA1LG_1LF1RD_---0LG_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LA0LA_1RB1RF_1LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RA0RA_1LB1LF_1RE1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_23 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD---_1LE1LA_1LA0LD_1RG0RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD---_1RE1RA_1RA0RD_1LG0LA_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1807_24 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RA_1LE1LF_0LA1RD_1LA1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LA_1RE1RF_0RA1LD_1RA1LA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
