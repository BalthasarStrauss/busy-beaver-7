(* CTL7D_759.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 759) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_00 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RB_1LC1LF_0RC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LB_1RC1RF_0LC1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_01 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RB_1LC1RF_0LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LB_1RC1LF_0RG---_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_02 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RB_1LF1LB_0LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LB_1RF1RB_0RB0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_03 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_0RC---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_0LC---_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_04 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_1LA---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_1RA---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_05 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_1LF0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_1RF0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_06 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_1LG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_1RG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_07 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LF_0RC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RF_0LC0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_08 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_1RE0LE_1LC1RA_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_1LE0RE_1RC1LA_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_09 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_1RE1RB_1LC0RE_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_1LE1LB_1RC0LE_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_10 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_1RE1RB_1LC1LB_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_1LE1LB_1RC1RB_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_11 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_1RE1RB_1LC1RA_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_1LE1LB_1RC1LA_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_759_12 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1LC_1RE1RA_1RF---_1LC1LD_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1RC_1LE1LA_1LF---_1RC1RD_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_759_13 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1RD_0RE1RA_1LF0LE_1LB---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1LD_0LE1LA_1RF0RE_1RB---_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_14 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RC_0LE0RA_0RG1LF_0LB---_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LC_0RE0LA_0LG1RF_0RB---_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_15 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RC_0LE0RA_0RG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LC_0RE0LA_0LG1RF_0RB---_1LD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_16 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0LE_0LE1LD_1RF0LB_1RA---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0RE_0RE1RD_1LF0RB_1LA---_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_17 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0LF_0LE---_0LF1LE_1RA1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0RF_0RE---_0RF1RE_1LA1RF_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_18 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0LF_0LE---_1LB1LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0RF_0RE---_1RB1RE_1LA1RF_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_19 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1LC_1LC1RE_0RA0RF_0LF1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1LD1RC_1RC1LE_0LA0LF_0RF1RB_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_20 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1LC_1LE1RF_0LE1LB_0RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1LD1RC_1RE1LF_0RE1RB_0LA0LE_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_21 : ~halts (TM_from_str "1RB0RG_0RC0LD_0LD1LF_1LE0LE_1LB1LC_1RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_0RD1RF_1RE0RE_1RB1RC_1LG---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_22 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA1RF_0LA1LE_1LD0RD_---1RA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA1LF_0RA1RE_1RD0LD_---1LA_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_23 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA1RF_0LA1LE_1LD1LD_---1RA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA1LF_0RA1RE_1RD1RD_---1LA_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_759_24 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA1RG_0LF1LE_1LD0RD_1RB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA1LG_0RF1RE_1RD0LD_1LB1RA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
