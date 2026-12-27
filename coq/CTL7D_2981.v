(* CTL7D_2981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RB1LD_0LE1LB_1LA---_1RA0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LB1RD_0RE1RB_1RA---_1LA0RE_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2981_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0RD1LC_1LF1RA_0RG1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0LD1RC_1RF1LA_0LG1RD_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_1LE---_0RE1LA_1LE1RF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LD0RC_1RE---_0LE1RA_1RE1LF_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_03 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD0LC_1LE0RB_0LB0LF_0LB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD0RC_1RE0LB_0RB0RF_0RB0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_05 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE1RD_---1RC_0RF1LE_1LG1RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE1LD_---1LC_0LF1RE_1RG1LA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LA1LA_0RF1LE_0LC0RD_---1RB_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RA1RA_0LF1RE_0RC0LD_---1LB_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_07 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD1LC_1LE1LE_1RF0LA_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD1RC_1RE1RE_1LF0RA_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_08 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LG_1RE0LG_1RF0RG_1LC1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RG_1LE0RG_1LF0LG_1RC1LA_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_09 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RF_0LF0LA_0LB0LA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LF_0RF0RA_0RB0RA_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_10 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1LF_1RE---_1LF0LA_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1RF_1LE---_1RF0RA_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_11 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1LB_0LE1LD_0RF1LA_0LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD1RB_0RE1RD_0LF1RA_0RA0RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_12 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_0LF0LE_0RD1LE_1LA---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_0RF0RE_0LD1RE_1RA---_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_13 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_0LE0LD_1RF1LD_0RA---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LE_0RE0RD_1LF1RD_0LA---_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2981_14 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD1RE_1LE0RB_0RF0LC_---1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD1LE_1RE0LB_0LF0RC_---1LA_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_15 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RE_1LB0LD_1RA---_1RG1RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LE_1RB0RD_1LA---_1LG1LB_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2981_16 : ~halts (TM_from_str "1RB1RA_0LC0RE_---1LD_1RA1LE_0RC1LF_1RG1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_---1RD_1LA1RE_0LC1RF_1LG1RG_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2981_17 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LG1LD_1LE0LC_1LF0RA_1LA---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RG1RD_1RE0RC_1RF0LA_1RA---_0LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_18 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_0RC1RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_0LC1LG_1LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_19 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_0LE0LG_1LF0RD_0LC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA0RD_0RE0RG_1RF0LD_0RC1LA_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF1RG_0LE1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF1LG_0RE1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_1RA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_1LA0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2981_23 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LB_0LE0LC_0RF0LD_1RG---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RB_0RE0RC_0LF0RD_1LG---_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2981_24 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1LB_0RE1LE_---1RA_1LF0LG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD1RB_0LE1RE_---1LA_1RF0RG_1RC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
