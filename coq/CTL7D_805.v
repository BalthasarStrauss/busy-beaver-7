(* CTL7D_805.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 805) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_805_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE1LA_0RF0LE_1RA---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE1RA_0LF0RE_1LA---_1LC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_805_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE1LE_0RF0LE_1RA---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE1RE_0LF0RE_1LA---_1LC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_805_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE1RF_0RF0LE_1RA---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE1LF_0LF0RE_1LA---_1LC1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_0LB0RC_1RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_0RB0LC_1LA1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LA0RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LA0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_07 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1LE0LD_0LF1LE_1RG0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1RE0RD_0RF1RE_1LG0RC_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_08 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LD0LC_1RE0LF_1RE0RA_---1LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0RD0RC_1LE0RF_1LE0LA_---1RB_0LA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_09 : ~halts (TM_from_str "1RB0RG_1LC1RG_0RF0LD_1LE0LA_0LB0RB_1RD1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0LF0RD_1RE0RA_0RB0LB_1LD1LC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_10 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0LG_1RE1LF_---1RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0RG_1LE1RF_---1LA_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_11 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RG1LD_1LE0LF_0RF---_1LF1LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1LG1RD_1RE0RF_0LF---_1RF1RC_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_12 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0LG_0RF1RE_1LF0RA_1RD1LC_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD0RG_0LF1LE_1RF0LA_1LD1RC_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_13 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RF_1LE0RD_1LF0LD_1RA0LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD1LF_1RE0LD_1RF0RD_1LA0RE_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_14 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LA_1RE1LD_0LF0RA_0LC1LF_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0RA_1LE1RD_0RF0LA_0RC1RF_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_15 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RA_1LE0LG_1RF1LE_0RB1LD_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LA_1RE0RG_1LF1RE_0LB1RD_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_16 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RA_1LE1RA_1LF1LE_1RD0LF_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LA_1RE1LA_1RF1RE_1LD0RF_0RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_17 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_18 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LC_1LF1LE_1LC1LD_1RG0LA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RC_1RF1RE_1RC1RD_1LG0RA_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_19 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LE_1RF1LE_0LC1LE_0RA0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RE_1LF1RE_0RC1RE_0LA0LG_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_20 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LD0LE_1RF1LE_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LC_0RD0RE_1LF1RE_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_21 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RD_1LE1LC_1LF0LD_1RF0RA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LD_1RE1RC_1RF0RD_1LF0LA_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_22 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_1RA0LE_1LF0LE_0LG1LF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LF_1LA0RE_1RF0RE_0RG1RF_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_23 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_0LE0LD_0RF1LC_1RF0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_0RE0RD_0LF1RC_1LF0LG_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_805_24 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_0LE0LD_0RF1LC_1RF1LG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_0RE0RD_0LF1RC_1LF1RG_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
