(* CTL7D_3930.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3930) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_00 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RF1LD_1LE0LE_0RA0LD_1RG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0LF1RD_1RE0RE_0LA0RD_1LG1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_01 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RG1LD_1LE0LE_1RF1LD_0RD0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LG1RD_1RE0RE_1LF1RD_0LD0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_02 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RD_1RG0LE_1RF1LE_0LE0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LD_1LG0RE_1LF1RE_0RE0LC_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_03 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RA_0LA0LE_0RF0LB_0LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD1LA_0RA0RE_0LF0RB_0RG0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_04 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_05 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RG_1RE0LE_0RF0LD_1LG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0LG_1LE0RE_0LF0RD_1RG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_06 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_07 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_08 : ~halts (TM_from_str "1RB1RD_0LC1LA_1LF1LA_0RG0RE_1LC1RA_0RE0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RA_1RF1RA_0LG0LE_1RC1LA_0LE0RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_09 : ~halts (TM_from_str "1RB1RD_0RC1RF_1RD1LE_0LE0LC_1RA1LD_1RG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1LD1RE_0RE0RC_1LA1RD_1LG0LD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3930_10 : ~halts (TM_from_str "1RB1RD_1LB1LC_1LD1RE_0RA0LE_1LF0LC_---1LG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1RD1LE_0LA0RE_1RF0RC_---1RG_1LG0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_11 : ~halts (TM_from_str "1RB1RD_1LC---_1LF0RD_0RB0RE_1RC0RG_1LE1LB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF0LD_0LB0LE_1LC0LG_1RE1RB_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3930_12 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_0LF1RF_1LG1LF_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_0RF1LF_1RG1RF_0LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_13 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_1LF1LE_0LG0RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_1RF1RE_0RG0LG_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_14 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_0RG1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_0LG1RE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_15 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_1LE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_1RE0LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_16 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LE1LD_0RD0LB_1RA1RE_1RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RE1RD_0LD0RB_1LA1LE_1LA1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_17 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD0LB_1RC1RE_1RF---_0RA0RB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD0RB_1LC1LE_1LF---_0LA0LB_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_18 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_0RA0LC_1RC0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_0LA0RC_1LC0RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_19 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD0LC_1LE1RE_1RF1LA_1LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD0RC_1RE1LE_1LF1RA_1RC1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_20 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RE1LD_0LC1LC_0LF1RA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LE1RD_0RC1RC_0RF1LA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_21 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_0RA1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_0LA1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_22 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RD0LD_0LE1LF_1RE0RB_0LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LD0RD_0RE1RF_1LE0LB_0RA0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_23 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1RA_1LE0RC_1RA0LF_0RB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA1LA_1RE0LC_1LA0RF_0LB0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3930_24 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RA_0LD1LB_1RD1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD1LA_0RD1RB_1LD1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
