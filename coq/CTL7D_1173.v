(* CTL7D_1173.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1173) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RA_1LE0LD_0LF1LC_1RG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1LA_1RE0RD_0RF1RC_1LG---_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RA_0LE0LD_1RG1LA_1RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LA_0RE0RD_1LG1RA_1LA0RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LE0LD_0RB1LA_1LF1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LC_0RE0RD_0LB1RA_1RF1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LE0LG_0RB1LA_1LF1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LC_0RE0RG_0LB1RA_1RF1RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_04 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RF_1LA0RG_0LA1LC_0RA1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LF_1RA0LG_0RA1RC_0LA1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RA_0LA1LD_1RF0LA_---0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD1LA_0RA1RD_1LF0RA_---0LG_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_06 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD1LE_1RG0LC_1RF0RA_---0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD1RE_1LG0RC_1LF0LA_---0LG_1RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_07 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RB_---1LA_0LF0LG_0LB1LD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD0LB_---1RA_0RF0RG_0RB1RD_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RB_---1LA_0LF0LG_0LB1LD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD0LB_---1RA_0RF0RG_0RB1RD_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RF_0LB1LA_0LD1LC_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD0LF_0RB1RA_0RD1RC_1LG1RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_10 : ~halts (TM_from_str "1RB1LE_1RC1RA_0LD0RG_1LF1LE_1LC0LE_1RC---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_0RD0LG_1RF1RE_1RC0RE_1LC---_1LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_11 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RA_1RE1LD_0LD0LF_---1LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LA_1LE1RD_0RD0RF_---1RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_12 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RB_0LG0RA_0LF0LC_1LA1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LB_0RG0LA_0RF0RC_1RA1LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_13 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD---_1RE1RG_1RF0RB_1LF1LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD---_1LE1LG_1LF0LB_1RF1RD_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_14 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0LF_1LE1RG_1LA0LE_0LC0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0RF_1RE1LG_1RA0RE_0RC0RF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_15 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_---0LA_1RF0LC_1LB1LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_---0RA_1LF0RC_1RB1RG_0LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1173_17 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_1LA1LC_0LD0LF_---0LG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_1RA1RC_0RD0RF_---0RG_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1173_18 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_1LA1LC_0LD0LF_---1LG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_1RA1RC_0RD0RF_---1RG_1LF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_19 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_1LA0LA_1RB1RG_0RD1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_1RA0RA_1LB1LG_0LD1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_20 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1LC_1RF1LA_0LC0LG_0RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1RC_1LF1RA_0RC0RG_0LB1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RF_---0LE_1RD1LA_1LA0RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LF_---0RE_1LD1RA_1RA0LG_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_22 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RF_0LF0LA_1LA0LD_1LB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LF_0RF0RA_1RA0RD_1RB1RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_23 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RG_---0LE_0LA0LF_1LE0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LG_---0RE_0RA0RF_1RE0RC_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1173_24 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RA_1LD0LA_1RF0LE_0LA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1LD0LA_1RD0RA_1LF0RE_0RA0LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
