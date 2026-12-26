(* CTL7D_1666.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1666) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_00 : ~halts (TM_from_str "1RB1RB_0RC0RA_1RD0LE_1RE1RB_0RF0LG_1LD---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LA_1LD0RE_1LE1LB_0LF0RG_1RD---_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_01 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD0LE_0LC0RF_1RA0LF_1LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_1RD0RE_0RC0LF_1LA0RF_1RE1LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_02 : ~halts (TM_from_str "1RB1RB_0RC1RG_1RD0RF_1LE1LE_1RA1LF_1LE0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1LD0LF_1RE1RE_1LA1RF_1RE0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_03 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LA_1RA1LF_0LC0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RA_1LA1RF_0RC0LG_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1666_04 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD1LC_1LE0LA_1RF1LG_---0RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD1RC_1RE0RA_1LF1RG_---0LA_0RC0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_05 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RE1LD_1LC0LC_0RA1RF_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1LE1RD_1RC0RC_0LA1LF_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1666_06 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RD_1RE0RA_1LF0RG_1RC0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LD_1LE0LA_1RF0LG_1LC0RB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_0RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_0LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_08 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD0LA_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1LD0RA_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_09 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_10 : ~halts (TM_from_str "1RB1RC_0LA0LG_1RD0RB_1LE0RA_1LF1LF_1LB0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RG_1LD0LB_1RE0LA_1RF1RF_1RB0RE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_11 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LD_1LE0LC_1LA1LE_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_0LD0RD_1RE0RC_1RA1RE_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_12 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0LA_1RE0RC_1LF1RB_1LB0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD0RA_1LE0LC_1RF1LB_1RB0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_13 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0LD_0RE1RD_1LF1RA_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0RD_0LE1LD_1RF1LA_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_14 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LF0RA_1LD1LF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RF0LA_1RD1RF_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_15 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LF_1LF0RA_0LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RF_1RF0LA_0RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_16 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LG_1RF0RA_1LD1LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RG_1LF0LA_1RD1RF_0RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_17 : ~halts (TM_from_str "1RB1RC_0LC---_1RA0RD_1LE1RD_0RD0LF_1LC0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LA0LD_1RE1LD_0LD0RF_1RC0RG_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_18 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RG1RD_1LE---_0LF0LE_1RF1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RA_0LG1LD_1RE---_0RF0RE_1LF1RB_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_19 : ~halts (TM_from_str "1RB1RC_0LC0LD_1LB1RC_1RE1LD_1RF0RA_---0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_1RB1LC_1LE1RD_1LF0LA_---0LG_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1666_20 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_1LA0LF_1RA1LE_1LG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1LE1RD_1RA0RF_1LA1RE_1RG0RC_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_21 : ~halts (TM_from_str "1RB1RC_0LC1LA_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_22 : ~halts (TM_from_str "1RB1RC_0LC1LB_0RE1LD_1LB1LE_1RF0LB_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_0LE1RD_1RB1RE_1LF0RB_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_23 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_1LE0LE_1LB0LA_0RD0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LA_1RE0RE_1RB0RA_0LD0RG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1666_24 : ~halts (TM_from_str "1RB1RC_0RC0RC_0RD0LE_1LE1RF_1LC1LD_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LC_0LD0RE_1RE1LF_1RC1RD_1LG0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
