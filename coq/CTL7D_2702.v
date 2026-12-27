(* CTL7D_2702.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2702) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2702_00 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1LE_1LA1RA_1RC0RF_0RG0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1RE_1RA1LA_1LC0LF_0LG0LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1LE_0RE0LG_1LC0RF_1LG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1RE_0LE0RG_1RC0LF_1RG1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RA_1LE---_1LF0LF_0RC0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LA_1RE---_1RF0RF_0LC0RE_1LC1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_03 : ~halts (TM_from_str "1RB0LA_1LC---_1LG0RD_0LD1RE_1LF0RA_0LC1LC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RG0LD_0RD1LE_1RF0LA_0RC1RC_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2702_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1LD0RE_1LD1RC_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_1RD0LE_1RD1LC_1LA0LG_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RD0LD_1RA0RG_0RF---_0LC0RB_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LD0RD_1LA0LG_0LF---_0RC0LB_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD0LC_0LE0LG_0RA1RG_0RD---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD0RC_0RE0RG_0LA1LG_0LD---_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_07 : ~halts (TM_from_str "1RB0LA_1LC1LB_0LD0LC_1RD0RE_1LA1RF_---1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_0RD0RC_1LD0LE_1RA1LF_---1LG_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2702_08 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_0RG0RE_0RF1RD_1LF1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1LD1RB_0LG0LE_0LF1LD_1RF1LE_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_09 : ~halts (TM_from_str "1RB0LA_1RC0LB_0LD0RE_1LE1LD_0RF1LA_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_0RD0LE_1RE1RD_0LF1RA_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_10 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0RF_0LE0LB_0RF1RA_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0LF_0RE0RB_0LF1LA_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_11 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD1LD_0LE0RF_1RA1LE_1RE1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD1RD_0RE0LF_1LA1RE_1LE1RC_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RD_0LE1LG_0RA1RF_1LD0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD1LD_0RE1RG_0LA1LF_1RD0LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_1RA0RF_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_1LA0LF_---1LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_14 : ~halts (TM_from_str "1RB0LB_0RC---_0RD1RC_0LE1LG_0RF0LD_1RG0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_0LD1LC_0RE1RG_0LF0RD_1LG0LA_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_15 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1LB0LG_1LG0RF_1RD0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_1RD1LE_1RB0RG_1RG0LF_1LD0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_16 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0RD_---1RC_1RC1LF_0RG0LB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1RA0LD_---1LC_1LC1RF_0LG0RB_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_17 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RG0RD_1RE1LD_---1RF_1LB1RC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LG0LD_1LE1RD_---1LF_1RB1LC_0LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_18 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_1RG0LE_1RE1RF_0RA1RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RA_1LG0RE_1LE1LF_0LA1LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_19 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LD0LC_1RD0RE_1LB1RE_1LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0RD0RC_1LD0LE_1RB1LE_1RG1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_20 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1LA_0LF0LE_1RF0RA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_1RE1RA_0RF0RE_1LF0LA_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_21 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD1LA_1LE0RF_0LB1LE_0RG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1LD1RA_1RE0LF_0RB1RE_0LG0LE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_22 : ~halts (TM_from_str "1RB0LB_1RC0RB_0LD0LF_0RA1RE_1LE0LA_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LB_0RD0RF_0LA1LE_1RE0RA_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_23 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RG_1LA0LD_0RF---_1LB1RB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LG_1RA0RD_0LF---_1RB1LB_1LA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2702_24 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
