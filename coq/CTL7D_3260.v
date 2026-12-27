(* CTL7D_3260.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RF_1LA1LB_1RG1LB_1LD1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LF_1RA1RB_1LG1RB_1RD1LB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RA_1RF0LE_1LC1LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LA_1LF0RE_1RC1RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RA_1RF0LE_1LC1LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LA_1LF0RE_1RC1RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_1RE1LD_0RF1LA_---1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LE_1LE1RD_0LF1RA_---1RG_1LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RC_1RB1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LC_1LB1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1RB1LA_1LC1RF_---0RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LE_1LB1RA_1RC1LF_---0LG_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RA_1RF1LE_0LG1LA_1RC---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LA_1LF1RE_0RG1RA_1LC---_1RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB---_0RG1RE_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB---_0LG1LE_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3260_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LD0RE_0LG1LC_1RA0LF_0LC---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RD0LE_0RG1RC_1LA0RF_0RC---_0RE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_1LA0LE_1LD1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LA_1RA0RE_1RD1RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RB_1LA1LE_0RG1LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LB_1RA1RE_0LG1RD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LF_0RE1LD_---0LF_0LC0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1RF_0LE1RD_---0RF_0RC0LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_12 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LA_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1LD_1LA0LA_1LB1LF_0LG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1RD_1RA0RA_1RB1RF_0RG1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_14 : ~halts (TM_from_str "1RB0LE_0LC0RD_---0LD_1LE1LA_1LF0LB_1RG1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_---0RD_1RE1RA_1RF0RB_1LG1RF_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_15 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RF1LD_1RA1LG_---0LC_0RD1RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_1LF1RD_1LA1RG_---0RC_0LD1LF_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_16 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG1LD_1LE1LF_0LF1LE_0RA1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1LG1RD_1RE1RF_0RF1RE_0LA1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_17 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA0LD_0LE1LD_1RC1LE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0LA0RD_0RE1RD_1LC1RE_1LG1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_18 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RC0LD_1LE0LB_1LF1LC_1RG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LC0RD_1RE0RB_1RF1RC_1LG---_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3260_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1LA0RG_1LF0LC_0LG0LC_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1RA0LG_1RF0RC_0RG0RC_1RB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_20 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RB_1RA---_1LF1LE_1LG1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LB_1LA---_1RF1RE_1RG1RD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_21 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LE1RB_1LA0LF_1LC1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RA_1RE1LB_1RA0RF_1RC1RG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_22 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_0LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_0RA1RG_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_23 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RC_0LA1LA_0LB1LF_1LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LC_0RA1RA_0RB1RF_1RG0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3260_24 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RA_1LE0RC_1LG1LF_0LB---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD1LA_1RE0LC_1RG1RF_0RB---_0LC1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
