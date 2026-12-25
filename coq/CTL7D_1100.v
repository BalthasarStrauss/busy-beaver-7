(* CTL7D_1100.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1100) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_0LE0RB_1LF1RE_0LB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_0RE0LB_1RF1LE_0RB0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE0LD_0LF0LF_1RF0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LA0RD_0RE0RD_0RF0RF_1LF0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1LD_1RE0LC_---0RF_1LG1RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1RD_1LE0RC_---0LF_1RG1LF_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LD_1RA0LC_0RF1RB_1RD1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RD_1LA0RC_0LF1LB_1LD1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LD_0LE0RA_0LF1LD_1RC0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RD_0RE0LA_0RF1RD_1LC0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1100_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LG0LD_0RE1LF_1RC---_1LC1RA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RG0RD_0LE1RF_1LC---_1RC1LA_1LA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0LF_1LA1RF_1RA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0RE0RF_1RA1LF_1LA1RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_08 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LA_1RE0LD_1LF1RA_1LD1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0RA_1LE0RD_1RF1LA_1RD1RF_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1LF1LE_1LG0LD_1RA0RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1RF1RE_1RG0RD_1LA0LE_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1100_10 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_1LE1RE_0LA1LF_0LD1RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LC_1RE1LE_0RA1RF_0RD1LA_1RD0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RD_1RA0LE_0LF0LD_1RF0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0LD_1LA0RE_0RF0RD_1LF0RC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0LB_1RE0LC_1RF0RA_1LD0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0RB_1LE0RC_1LF0LA_1RD0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1LE0LC_0LA0RF_---1RG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1RE0RC_0RA0LF_---1LG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RE0LC_1RA0RA_1RE---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_1LE0RC_1LA0LA_1LE---_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_15 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1LE1RD_0RE0LF_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RF_1RE1LD_0LE0RF_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_16 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_1LE0LD_1LF1LE_0RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_1RE0RD_1RF1RE_0LG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_17 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RF_1RA1LE_0LF0LD_1RD0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0LF_1LA1RE_0RF0RD_1LD0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_18 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1LG_---1LE_1RA0RF_1RE0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1RG_---1RE_1LA0LF_1LE0RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_19 : ~halts (TM_from_str "1RB1LA_0LA0LC_---0LD_1RE1LB_0RF1RE_1LF1LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---0RD_1LE1RB_0LF1LE_1RF1RG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_20 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_0RB1RE_1LF1LG_---0LD_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LB1LD_0LB1LE_1RF1RG_---0RD_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_21 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC0RD_1RE0LF_1RF0RD_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC0LD_1LE0RF_1LF0LD_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_22 : ~halts (TM_from_str "1RB1LA_0LC0RD_1LD1LB_0RA0RE_0LA0LF_1LG---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LD_1RD1RB_0LA0LE_0RA0RF_1RG---_1RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_23 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LE1RF_0LA1LE_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RE1LF_0RA1RE_1LG1LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1100_24 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RG_1LB0RE_1LD1LF_0RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LG_1RB0LE_1RD1RF_0LB---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
