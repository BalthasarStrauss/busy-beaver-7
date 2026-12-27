(* CTL7D_3516.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3516) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3516_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1RA_1RE---_1LA1LG_1LG0LA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1LA_1LE---_1RA1RG_1RG0RA_1RB1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_0LD1RC_1LE1RA_---0LA_0LE1LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0RD1LC_1RE1LA_---0RA_0RE1RA_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_02 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RF_1LE0LC_0RA0LD_1RG---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LF_1RE0RC_0LA0RD_1LG---_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LG_1RE1LG_0LA---_1LA0LD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RG_1LE1RG_0RA---_1RA0RD_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_04 : ~halts (TM_from_str "1RB1LF_0RC1LC_0RD1RG_1RE0RF_1LA1LA_1LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_0LD1LG_1LE0LF_1RA1RA_1RA0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_05 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD0RB_1LD1LE_0LA0LG_0RE1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD0LB_1RD1RE_0RA0RG_0LE1RF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_06 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RA_1LE1RG_1LA1LE_0LE1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LA_1RE1LG_1RA1RE_0RE1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_07 : ~halts (TM_from_str "1RB1LF_1LC---_0RF0RD_1RA0LE_1RC0LG_1LG1RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LF0LD_1LA0RE_1LC0RG_1RG1LC_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_08 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RD0LB_1RG1RE_0RA0RF_1LB1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LD0RB_1LG1LE_0LA0LF_1RB1LD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3516_09 : ~halts (TM_from_str "1RB1LF_1LC1LF_1LG1LD_1RE0RG_---0RA_1RB1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_1RG1RD_1LE0LG_---0LA_1LB1LF_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RF1LD_0RB1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LF1RD_0LB1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_11 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LD0RD_1RB1LE_1RF1LA_0RB0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0RD0LD_1LB1RE_1LF1RA_0LB0RG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RC_1LE0LA_0LB1LD_0LG0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LC_1RE0RA_0RB1RD_0RG0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RA_1LE0LD_1RA1LE_---0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LA_1RE0RD_1LA1RE_---0RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LC_1LE1RD_1LA1LA_1RC0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0RC_1RE1LD_1RA1RA_1LC0RE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_15 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0LF_1RE0RC_1LC0RG_1LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0RF_1LE0LC_1RC0LG_1RC0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_16 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1RF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1LF0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_17 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LF_1RE0RC_1LC0RG_1LC0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0RF_1LE0LC_1RC0LG_1RC0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_18 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LG_0LD1LE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0RG_0RD1RE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_19 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1RC_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LD1LC_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_20 : ~halts (TM_from_str "1RB1LG_1LC0LD_---1LD_1LE0RF_1LF1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---1RD_1RE0LF_1RF1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_21 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LA0LD_1RE1LF_0LF1RF_1RB0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RA0RD_1LE1RF_0RF1LF_1LB0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RD0LC_1RE---_0RF1RA_0LB1RA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LD0RC_1LE---_0LF1LA_0RB1LA_0LG1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_23 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB0LA_1RA0LF_0LB0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE1RD_1LB0RA_1LA0RF_0RB0RE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3516_24 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RF0RD_1LA0LE_1LD---_1RD0RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1LF0LD_1RA0RE_1RD---_1LD0LC_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
