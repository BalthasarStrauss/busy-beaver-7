(* CTL7D_6032.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6032) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_0RA0LB_0RF1LF_0LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_0LA0RB_0LF1RF_0RG0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD1LC_0RE0LA_1LD1RF_0LB1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD1RC_0LE0RA_1RD1LF_0RB1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_02 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LE_1LG1LC_1LF0RA_1RE1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RE_1RG1RC_1RF0LA_1LE1RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_03 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RA_1LE0LA_1LB1LE_0LG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LA_1RE0RA_1RB1RE_0RG---_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6032_04 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RF_1LE1LD_0RA0LD_0RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1LF_1RE1RD_0LA0RD_0LG1LA_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_05 : ~halts (TM_from_str "1RB0RC_0LC0LA_1LG0RD_1LE0LB_0RF1RF_1LB1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1RG0LD_1RE0RB_0LF1LF_1RB1LE_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_06 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LB0RD_1RC1RD_1LF1LG_0LB0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RB0LD_1LC1LD_1RF1RG_0RB0RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_07 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD0RB_1RE0LD_1RF1RC_0RE0RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_08 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_1LB1LE_0LF1LG_0LG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_1RB1RE_0RF1RG_0RG---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_09 : ~halts (TM_from_str "1RB0RC_1LB1RC_---0RD_0RE0LB_0RF0RC_1LG1LA_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_---0LD_0LE0RB_0LF0LC_1RG1RA_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD0RA_1LE---_1RB0LG_0RB1LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD0LA_1RE---_1LB0RG_0LB1RE_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_11 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1LG_0LD1RA_1LG1LF_0RC0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1RD1RG_0RD1LA_1RG1RF_0LC0LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_12 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0LA_0RE0LD_1LF0RB_0LE1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_0LD0RA_0LE0RD_1RF0LB_0RE1LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_13 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LD---_0LD1RA_0RF0RB_0RC0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1RD---_0RD1LA_0LF0LB_0LC0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_14 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RF_0LE0RA_0RB1LG_1RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LF_0RE0LA_0LB1RG_1LG---_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6032_15 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD---_1RE1RD_1RF1LA_1LG1LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD---_1LE1LD_1LF1RA_1RG1RF_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_16 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0LF_0RB0LE_1LF1LG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0RF_0LB0RE_1RF1RG_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_17 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG0LD_1LE1LF_1RA1LB_0LB---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG0RD_1RE1RF_1LA1RB_0RB---_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_18 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE1RA_1LA---_0LC1LF_0RC0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE1LA_1RA---_0RC1RF_0LC0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_19 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1RE1LF_1LA---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1LE1RF_1RA---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_20 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LE0RA_1RC0LC_0RA0LF_1LB---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RE0LA_1LC0RC_0LA0RF_1RB---_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_21 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RG_0RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_22 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RE_0RB1LA_0LD1LF_0RC0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD0LE_0LB1RA_0RD1RF_0LC0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_23 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1RA_0RF1LB_0RB0LG_1RA---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD1LA_0LF1RB_0LB0RG_1LA---_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6032_24 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD0RG_1LB0RC_---1LF_0LF1RB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1LD0LG_1RB0LC_---1RF_0RF1LB_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
