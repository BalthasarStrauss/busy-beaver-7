(* CTL7D_977.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 977) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_00 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LE1RF_0LA1LE_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RE1LF_0RA1RE_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_01 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LE1RG_1RA1LF_1LB1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RE1LG_1LA1RF_1RB1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_02 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LG_1LC1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RG_1RC1LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_03 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LA0RA_1LE1RG_0LF0LE_0LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RA0LA_1RE1LG_0RF0RE_0RA0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LC0LD_1RA0RF_0RB1RD_0LF0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RC0RD_1LA0LF_0LB1LD_0RF0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_05 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RG_0RE1RG_---0RF_1LF0LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LG_0LE1LG_---0LF_1RF0RA_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_06 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LF_0RE1LG_1LB0LB_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RF_0LE1RG_1RB0RB_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_07 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_---0LA_1LG1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_---0RA_1RG1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_08 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LF_1RB1LF_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RF_1LB1RF_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_09 : ~halts (TM_from_str "1RB1LA_1LC0LB_0RD1RA_1LF1RE_0RF0RG_1RC---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0LD1LA_1RF1LE_0LF0LG_1LC---_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE0LF_0RD0LF_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE0RF_0LD0RF_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_11 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD0LB_1RE1LE_0LF0RA_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD0RB_1LE1RE_0RF0LA_1RG1RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1LC_1LE1RD_1LF0LA_1RD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LD1RC_1RE1LD_1RF0RA_1LD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1RG_0RD0RF_0LE---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1LG_0LD0LF_0RE---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1LA0LE_1RF0LC_1RG1RB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1RA0RE_1LF0RC_1LG1LB_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_15 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE0LG_0RB0RF_1RB0LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE0RG_0LB0LF_1LB0RA_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_16 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LB_1RE0RG_1LA1RF_0RC1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD0RB_1LE0LG_1RA1LF_0LC1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_977_17 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RF_0LF0LE_0RD1LB_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LF_0RF0RE_0LD1RB_1LG1LE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_18 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD1RD_1RE0LB_1LB1RC_1LG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD1LD_1LE0RB_1RB1LC_1RG1RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_977_19 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RE_1LE0LE_0RF0LD_1LG1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LE_1RE0RE_0LF0RD_1RG1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_20 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD0LG_1RE---_1RF0RA_1RG1LA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD0RG_1LE---_1LF0LA_1LG1RA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_21 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RA_1RE0LD_1LC1RF_1LG---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LA_1LE0RD_1RC1LF_1RG---_1RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_22 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RD_0LE0LD_1RF1RG_0RA0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LD_0RE0RD_1LF1LG_0LA0LC_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_977_23 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB0RE_0LF0LA_1LD0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_0RB0LE_0RF0RA_1RD0LF_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_977_24 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0LF_0RG1LE_1RF0LC_---0RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0RF_0LG1RE_1LF0RC_---0LD_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
