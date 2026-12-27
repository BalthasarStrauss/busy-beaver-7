(* CTL7D_3600.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3600) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3600_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RG_1RF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LA0LG_0RB0LE_0LD1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF0RD_1RA0RG_0LB0RE_0RD1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG1LD_1LA0LF_1LD0LC_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG1RD_1RA0RF_1RD0RC_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_03 : ~halts (TM_from_str "1RB1RE_1LC0RC_---1LD_1RA0LG_0LE0RF_1RA1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_---1RD_1LA0RG_0RE0LF_1LA1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RD0LC_0LA1RG_1LF0RB_1RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LD0RC_0RA1LG_1RF0LB_1LA0RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LE_0RG1RF_0RC---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RE_0LG1LF_0LC---_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA0LD_1RC0LC_1LB1RF_0RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA0RD_1LC0RC_1RB1LF_0LG1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_1LC1LA_1LD0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_1RC1RA_1RD0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3600_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_1LE---_0LF0LC_1RG0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_1RE---_0RF0RC_1LG0RG_1RF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_09 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LB_0RD1RA_1LB0RF_0RG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RB_0LD1LA_1RB0LF_0LG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_10 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RA1LD_0LB1LF_0RA1RA_0LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LA1RD_0RB1RF_0LA1LA_0RG0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_11 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0RD1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0LD1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_0LB---_1RG0RF_0RG0LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_0RB---_1LG0LF_0LG0RB_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_13 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RA1RD_---1LA_0RC1RF_1LB0RB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LA1LD_---1RA_0LC1LF_1RB0LB_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA1LF_1LB0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA1RF_1RB0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_15 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1RE0RE_1LF0RE_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1LE0LE_1RF0LE_1LA0RF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_16 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RF_1LD0LA_1RB---_0RG1RC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LF_1RD0RA_1LB---_0LG1LC_0RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_17 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1LA_1LC0LE_1RD0LF_---1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD1RA_1RC0RE_1LD0RF_---1RG_0RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_18 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1LC_1RA0LC_1LF1RA_---0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1RC_1LA0RC_1RF1LA_---0LG_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_19 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LF_1LE0LD_0RA1LC_1RE1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0RF_1RE0RD_0LA1RC_1LE1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_20 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RB_0RA1LC_0LF0LE_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LB_0LA1RC_0RF0RE_1LG1RF_---1LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_21 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0LG_0LA0RA_1LF---_0RB0LC_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0RG_0RA0LA_1RF---_0LB0RC_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_22 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RF0RD_0LE---_1LB1LE_0RG1RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_0LF0LD_0RE---_1RB1RE_0LG1LC_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_23 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE1LD_0RE0LC_0RA1LC_---0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE1RD_0LE0RC_0LA1RC_---0LG_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3600_24 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD0RB_1LE0LE_1RF1LD_0RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD0LB_1RE0RE_1LF1RD_0LC1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
