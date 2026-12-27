(* CTL7D_2550.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2550) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LE_1RA0LE_0LG1LC_0LD0RD_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RE_1LA0RE_0RG1RC_0RD0LD_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_01 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LC_1LE0RA_1LC1LE_1LG0LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RC_1RE0LA_1RC1RE_1RG0RF_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_02 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LF_1RE0RC_0LA1RB_1LC0LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RF_1LE0LC_0RA1LB_1RC0RG_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_03 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LG_1RF1LE_0RA0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RB0RG_1LF1RE_0LA0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RA_1LE0LD_1LB1LE_0RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LA_1RE0RD_1RB1RE_0LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_06 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1LD_1RA1LE_1LD0LC_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1RD_1LA1RE_1RD0RC_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_07 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1RG_1LE1RE_0LF0RD_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1LG_1RE1LE_0RF0LD_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LG_1LE0LD_1LA1LC_0LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0RG_1RE0RD_1RA1RC_0RC0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2550_09 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE1LD_1LB1LC_1RF0RB_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE1RD_1RB1RC_1LF0LB_---0LG_1LA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_10 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF1RD_1LE---_1RE1LB_0RA1LA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF1LD_1RE---_1LE1RB_0LA1RA_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_11 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1RD_1RC0RG_1LB0RE_0LB0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1LD_1LC0LG_1RB0LE_0RB0RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_12 : ~halts (TM_from_str "1RB1RG_0RC---_0RD1LF_1RE1RA_1LC1RG_1LE1LD_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD1RF_1LE1LA_1RC1LG_1RE1RD_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_13 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_1LE0LA_0LA0RF_1LA0LD_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_1RE0RA_0RA0LF_1RA0RD_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_14 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD0RA_1RE1RG_1LF0LE_0RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0RD0LA_1LE1LG_1RF0RE_0LA0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_15 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_16 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LC1LA_0RF0LE_1LD0LE_1LF1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RC1RA_0LF0RE_1RD0RE_1RF1LA_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_17 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0LF_0LE0RF_1RA0LC_1RB1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD0RF_0RE0LF_1LA0RC_1LB1RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_18 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RE_1LE---_1RA1LF_1LG0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LE_1RE---_1LA1RF_1RG0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2550_19 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD0LE_0LE0LC_0RA1RF_0LD---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1RD0RE_0RE0RC_0LA1LF_0RD---_1LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_20 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE1LA_0RF1LC_1LG1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE1RA_0LF1RC_1RG1LE_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_21 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD0LC_1RE1LA_1RA1LF_---0RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1RD0RC_1LE1RA_1LA1RF_---0LA_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_22 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RA---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LA---_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2550_23 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RF1LD_0RE1LG_---1LC_1LG0RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LF1RD_0LE1RG_---1RC_1RG0LD_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2550_24 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RA1LD_1RE1LB_---0RF_0LD1RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LA1RD_1LE1RB_---0LF_0RD1LA_1LF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
