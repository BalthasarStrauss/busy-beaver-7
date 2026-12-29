(* CTL7D_6177.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6177) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_00 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_1RA0LE_1LA1LF_0LC---_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LB_1LA0RE_1RA1RF_0RC---_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6177_01 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0RF_1LE1LG_1RC1LC_0RA1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0RD0LF_1RE1RG_1LC1RC_0LA1LE_0RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD1LF_1LE0LE_0LE1RA_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD1RF_1RE0RE_0RE1LA_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6177_03 : ~halts (TM_from_str "1RB1LD_1LC0LC_1LD1LB_1RE1RG_---0RF_0LF0RA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1RD1RB_1LE1LG_---0LF_0RF0LA_0RC1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_---1RA_0RG0LE_1LA1LE_1RC1LG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---1LA_0LG0RE_1RA1RE_1LC1RG_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_05 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB1LA_0LE0RB_0LG0LF_1RC---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB1RA_0RE0LB_0RG0RF_1LC---_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_06 : ~halts (TM_from_str "1RB1LE_0LC0LA_1LF1RD_1RE---_1RC0LB_0RG0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RA_1RF1LD_1LE---_1LC0RB_0LG0RG_0LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_07 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RG_0LA0RB_1LF0LE_1LD---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0RD0LG_0RA0LB_1RF0RE_1RD---_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD---_0LD1RA_0RF0RE_1RG0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD---_0RD1LA_0LF0LE_1LG0RG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_09 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RD0RC_1LA---_1LF0RC_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1LD0LC_1RA---_1RF0LC_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RE_0LA---_1LE0RB_1LG0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LE_0RA---_1RE0LB_1RG0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_11 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_0LC0LG_0RB---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_0RF1RA_0RC0RG_0LB---_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_0RF0LA_1LD0LD_0RE1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LB_0LF0RA_1RD0RD_0LE1LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_13 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD0RB_1LE---_0LE1RA_0RG1LB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0LD0LB_1RE---_0RE1LA_0LG1RB_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LE_1LE0RB_1LF1RE_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RE_1RE0LB_1RF1LE_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_15 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD1RC_1LE0RG_1LB0LA_---0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD1LC_1RE0LG_1RB0RA_---0RG_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_16 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD---_1LD0RB_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD---_1RD0LB_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_17 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD---_0RE0RD_1RF0LG_1LA0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD---_0LE0LD_1LF0RG_1RA0LG_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_18 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RC_0LG0RE_1LA0RE_---1LD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LC_0RG0LE_1RA0LE_---1RD_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_19 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LA_1LE1RD_1LF1LC_1RB---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RA_1RE1LD_1RF1RC_1LB---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_20 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_0LE1RD_1LE0RB_1RF0LC_0RA---_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LC1RD_0RB0RE_0RD1LG_0LG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RC1LD_0LB0LE_0LD1RG_0RG---_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_22 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LD1RC_---1LE_1LF0LG_0RA1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RD1LC_---1RE_1RF0RG_0LA1RG_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6177_23 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RG1LD_0LE0RF_0RF1LG_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1LG1RD_0RE0LF_0LF1RG_0LA1LF_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6177_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RA1RE_0RB0RF_0LD0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
