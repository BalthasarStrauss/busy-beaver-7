(* CTL7D_2564.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2564) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LC0RG_0RA---_0RD0RD_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LE1RD_0RC0LG_0LA---_0LD0LD_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LC1RD_---0RE_1LF0RA_1LA0LA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RC1LD_---0LE_1RF0LA_1RA0RA_0RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_02 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0RF_0LF1LF_0RG0LA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1RE0LF_0RF1RF_0LG0RA_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_03 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_0LB1LF_0RE0LA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_0RB1RF_0LE0RA_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2564_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD1RA_1LE0RG_0RA0LC_1LB---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD1LA_1RE0LG_0LA0RC_1RB---_1LD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_05 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB---_1LE0LB_0RF1LD_1LD1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB---_1RE0RB_0LF1RD_1RD1LG_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_06 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RD_1RE1RA_1LB0RG_1LC1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LD_1LE1LA_1RB0LG_1RC1RB_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_07 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0LE_1LC0RC_0RB0LA_0LG1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0RE_1RC0LC_0LB0RA_0RG1RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1LE1RB_0LE0LA_1LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_1RE1LB_0RE0RA_1RA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LF0LE_0LG1LF_1LA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RF0RE_0RG1RF_1RA0RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LA1LD_---1LB_1RA0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_0RA1RD_---1RB_1LA0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_1LE0LD_1LF0LE_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_1RE0RD_1RF0RE_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2564_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RE_0RF0LE_0LD0RA_1LC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LE_0LF0RE_0RD0LA_1RC1RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2564_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RF_0RA0LE_0LD0LC_1RD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LF_0LA0RE_0RD0RC_1LD0LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_14 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD1RA_0RD0LE_1RB1LE_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD1LA_0LD0RE_1LB1RE_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_15 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1RB_1LG1RE_1LA---_1LC0RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD1LB_1RG1LE_1RA---_1RC0LA_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LB1LE_1LA0RA_1RD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RB1RE_1RA0LA_1LD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_17 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0RA_0RE0LG_1RF0LA_1LB---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0LA_0LE0RG_1LF0RA_1RB---_1RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2564_18 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RC_1LA0LE_1LF0RF_1LG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LC_1RA0RE_1RF0LF_1RG1LC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_19 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RG_1LE1RF_1LF---_1RA0LA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0LG_1RE1LF_1RF---_1LA0RA_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_20 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RA_1LF0LC_1LC0RD_0RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LA_1RF0RC_1RC0LD_0LB0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_21 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_22 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD---_1RE1RE_1RB1RF_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD---_1LE1LE_1LB1LF_1RG0LD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_23 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_1RE0LB_1RB0RF_0RE0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_1LE0RB_1LB0LF_0LE0LB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2564_24 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RC_1RE1LA_1LF0LC_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LC_1LE1RA_1RF0RC_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
