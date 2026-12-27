(* CTL7D_5540.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5540) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_00 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1LE_1LA---_0LE1RA_1LF1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1RE_1RA---_0RE1LA_1RF1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1LE_0LD0RA_1RF0LG_1LA1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD1RE_0RD0LA_1LF0RG_1RA1RF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA0LE_0LD0RA_0LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA0RE_0RD0LA_0RA0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA0LE_0LD0RA_0LA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA0RE_0RD0LA_0RA1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_0LE0RA_0LF0LD_1RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_0RE0LA_0RF0RD_1LA0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_06 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD0RG_0LA---_1LF1LD_0RF0RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RD0LG_0RA---_1RF1RD_0LF0LB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA1RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_08 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RF_0RE0RB_1LA1LF_0LA1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LF_0LE0LB_1RA1RF_0RA1LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_09 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RG_1RE1LE_1LF0LD_---1LB_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD1LG_1LE1RE_1RF0RD_---1RB_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_0RD0LG_0RE1RC_1LF1LC_1LE---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0LD0RG_0LE1LC_1RF1RC_1RE---_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_11 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RB_0LE1LB_1RC1LF_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LB_0RE1RB_1LC1RF_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1LG---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LA0LE_0LD0RA_1RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RA0RE_0RD0LA_1LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RG_1LA1LF_1LD---_0LD0RB_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LG_1RA1RF_1RD---_0RD0LB_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_15 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1LE1RB_0RB0LF_1LC0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RA_1RE1LB_0LB0RF_1RC0RA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5540_16 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LG1LD_1RE0RD_1LB0RD_0LA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_0RG1RD_1LE0LD_1RB0LD_0RA---_0RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC1LG_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_1RA0RE_0RC1RG_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_18 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA1LD_0RB0RA_0LF1LG_1LD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LA1RD_0LB0LA_0RF1RG_1RD0RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_19 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE1RD_---1RC_0RF0LA_0RB1RF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE1LD_---1LC_0LF0RA_0LB1LF_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_20 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RC1LD_1LA1RF_0LF1RB_0LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LC1RD_1RA1LF_0RF1LB_0RG0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5540_21 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LE0LD_0RB1RB_0RF1LG_0RB---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RE0RD_0LB1LB_0LF1RG_0LB---_1RE1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_22 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RE0LD_1LB1LF_0RA1RB_---0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LE0RD_1RB1RF_0LA1LB_---0RG_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_23 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1LG0LA_1RF0RA_0RF1LB_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LC_1RG0RA_1LF0LA_0LF1RB_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5540_24 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_0RF0LE_0LA0LC_0LG0RD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_0LF0RE_0RA0RC_0RG0LD_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
