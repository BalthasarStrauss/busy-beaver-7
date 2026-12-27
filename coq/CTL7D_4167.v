(* CTL7D_4167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_00 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1RD_0RB1LE_---0LF_1RD0LD_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1LD_0LB1RE_---0RF_1LD0RD_1LB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_01 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LC0LE_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RC0RE_1RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_02 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_1LG0LF_1RE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_1RG0RF_1LE0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_03 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LA1LC_1RA1RB_1LG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1RA1RC_1LA1LB_1RG1RD_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1RC0LC_1RA1RB_0LF0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1LC0RC_1LA1LB_0RF0RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_05 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_1RF0RC_---1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_1LF0LC_---1RA_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_0LE0LD_1RE1LC_0RG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_0RE0RD_1LE1RC_0LG1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_07 : ~halts (TM_from_str "1RB0RC_0LA0LC_1LD0RG_1LE---_1LF1LB_1LG0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RC_1RD0LG_1RE---_1RF1RB_1RG0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_08 : ~halts (TM_from_str "1RB0RC_0LA1LF_1LD0RF_0LE1LB_1LA0LG_1RC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RF_1RD0LF_0RE1RB_1RA0RG_1LC1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_09 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RG1LA_1LE1RA_1LF1RB_0RD0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1LG1RA_1RE1LA_1RF1LB_0LD0RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4167_10 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LB1LF_0RA1RG_1LD1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE0RD_1RB1RF_0LA1LG_1RD1LA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_11 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RA0LD_1RE1LF_1RC0LC_1LD1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LA0RD_1LE1RF_1LC0RC_1RD1RC_---0RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_12 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD0LC_1RE1LF_1LD0RA_0RC0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD0RC_1LE1RF_1RD0LA_0LC0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_13 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RF1LD_1LA0RF_---1RC_0RA0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LF1RD_1RA0LF_---1LC_0LA0RG_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_14 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RF_0LE0LG_0LF1LD_1RA1LF_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LF_0RE0RG_0RF1RD_1LA1RF_0LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_15 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD0RG_1LE---_1LG0LF_1LE1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RD0LG_1RE---_1RG0RF_1RE1RD_1LA0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_16 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RB_1LE1LC_1LA0LD_0RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LB_1RE1RC_1RA0RD_0LG1LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_17 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RF_1LE1LG_1LB0LD_1LF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LF_1RE1RG_1RB0RD_1RF0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_18 : ~halts (TM_from_str "1RB0RC_0RC1RB_1LD0RD_0LE1RG_1RF0LF_1RA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1RD0LD_0RE1LG_1LF0RF_1LA0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_19 : ~halts (TM_from_str "1RB0RC_1LA---_1LE0LD_0RC0RF_0LF1LD_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1RE0RD_0LC0LF_0RF1RD_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_20 : ~halts (TM_from_str "1RB0RC_1LA---_1RE0LD_1RE0LG_0RF1LE_1LG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE0RD_1LE0RG_0LF1RE_1RG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_21 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LG0LD_1LE0LB_1RF1LE_1LB0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1RG0RD_1RE0RB_1LF1RE_1RB0LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_22 : ~halts (TM_from_str "1RB0RC_1LA1LE_1RF1RD_0LB1LB_0LD1LC_---1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1LF1LD_0RB1RB_0RD1RC_---1LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4167_23 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1LD_1RA1RE_0LG0LF_1LE1LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LD1RD_1LA1LE_0RG0RF_1RE1RF_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4167_24 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0LD_0LE1LF_1LC1LC_1LG0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0RD_0RE1RF_1RC1RC_1RG0LE_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
