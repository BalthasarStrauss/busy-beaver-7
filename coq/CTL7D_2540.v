(* CTL7D_2540.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2540) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD1LF_1RE0RE_1LC0LB_0LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD1RF_1LE0LE_1RC0RB_0RG0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_01 : ~halts (TM_from_str "1RB1LC_1LB0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_02 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LA0RB_0LB1RE_0RG1RF_0LG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RA0LB_0RB1LE_0LG1LF_0RG0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_03 : ~halts (TM_from_str "1RB1LC_1LC1RA_1RC0LD_1LA1LE_1RG1LF_0RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LA_1LC0RD_1RA1RE_1LG1RF_0LB1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_04 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RG_0LE0RA_0LF1LE_0LA1LF_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LG_0RE0LA_0RF1RE_0RA1RF_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_05 : ~halts (TM_from_str "1RB1LC_1RC0LA_0LD1LB_1LE1LD_1RF---_1LA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_0RD1RB_1RE1RD_1LF---_1RA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2540_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LF_0RF1LE_1LG1LC_0LA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RF_0LF1RE_1RG1RC_0RA1LB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LE_0LC---_0RG0RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RE_0RC---_0LG0LB_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LG_0RE1LA_0RB0LF_1RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0RG_0LE1RA_0LB0RF_1LE1LB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD0RE_1LE1RB_1LA0LE_0RG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD0LE_1RE1LB_1RA0RE_0LG---_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_1LA0LE_1LA1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_1RA0RE_1RA1LF_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_1RE1LC_1LD1LF_---1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0RD_1LE1RC_1RD1RF_---1LG_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_12 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RC_0LE1LG_0LF0LE_0RC---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA1LC_0RE1RG_0RF0RE_0LC---_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_13 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LF0RD_1RE0LF_1RC0LE_1LA1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RF0LD_1LE0RF_1LC0RE_1RA1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RA_1RE0LA_0LA1LF_1LG1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LA_1LE0RA_0RA1RF_1RG1RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_15 : ~halts (TM_from_str "1RB1LD_0RC0RA_1LD1RE_0LE---_1RG0LF_1RE0LE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_1RD1LE_0RE---_1LG0RF_1LE0RE_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_16 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RA_0LE0LF_1LF0LB_1RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD0LA_0RE0RF_1RF0RB_1LA0RC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_17 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LC0LA_1LA0LA_0RE1RF_0RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RC0RA_1RA0RA_0LE1LF_0LG0LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_18 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LB0LD_1RE1LC_1LA1RF_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RB0RD_1LE1RC_1RA1LF_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_19 : ~halts (TM_from_str "1RB1LD_0RC1RE_0LD---_1LA0LF_0RG0RF_0RC1LA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0RD---_1RA0RF_0LG0LF_0LC1RA_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_20 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE0LD_1RA0LA_1RB0RF_1RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LE0RD_1LA0RA_1LB0LF_1LC0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_21 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LC_0RE0LA_0LF0RG_1RD---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RC_0LE0RA_0RF0LG_1LD---_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2540_22 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LB_1LE---_0LC1LA_0RC0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LA0RB_1RE---_0RC1RA_0LC0LG_1RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_23 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RD1LC_0RF1LE_---0LC_1LB1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LD1RC_0LF1RE_---0RC_1RB1LG_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2540_24 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA1RE_1RG1LB_---0LF_0RC1RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA1LE_1LG1RB_---0RF_0LC1LD_1RA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
