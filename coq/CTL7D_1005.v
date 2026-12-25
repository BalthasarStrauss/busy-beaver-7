(* CTL7D_1005.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1005) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_00 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE0LD_1RA0LA_1RB0RF_1RC0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LE0RD_1LA0RA_1LB0LF_1LC0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_01 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RA_1LA0RA_0RC0LB_1RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LA_1RA0LA_0LC0RB_1LG0LE_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_02 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RA_1LE1LA_0RC0LB_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LA_1RE1RA_0LC0RB_1LG0LE_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_03 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RA_1RA1LA_0RC0LB_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LA_1LA1RA_0LC0RB_1LG0LE_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_04 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RG0LD_1RA0LA_0LE0RF_1RC---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LG0RD_1LA0RA_0RE0LF_1LC---_1LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_05 : ~halts (TM_from_str "1RB1LD_1LC0LF_---0RA_1RE0RF_1RG1LB_1RE0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_---0LA_1LE0LF_1LG1RB_1LE0RE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_06 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1LB_1RG1RE_---1RA_1LB0RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1RB_1LG1LE_---1LA_1RB0LD_1LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_07 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LC_0LG0LE_1RA0LA_0LB0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RC_0RG0RE_1LA0RA_0RB0LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_08 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RD0LB_1RE0RC_1RB1LA_1LG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LD0RB_1LE0LC_1LB1RA_1RG1RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_09 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RE0RA_0LB0LF_1LA0LE_---0LG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LE0LA_0RB0RF_1RA0RE_---0RG_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_10 : ~halts (TM_from_str "1RB1LD_1LC0LG_---1RA_0LD1RE_0RC1RF_1LB1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---1LA_0RD1LE_0LC1LF_1RB1LD_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_11 : ~halts (TM_from_str "1RB1LD_1LC0LG_---1RA_0RC1RE_0RA1RF_1LB1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---1LA_0LC1LE_0LA1LF_1RB1LD_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_12 : ~halts (TM_from_str "1RB1LD_1LC0LG_---1RA_0RC1RE_0RD1RF_1LB1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---1LA_0LC1LE_0LD1LF_1RB1LD_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_13 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RF1RA_1LA0RE_---1RC_1RG1LB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_0LF1LA_1RA0LE_---1LC_1LG1RB_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_14 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1LA_1RE1RD_1LF0LC_0LC1LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1RA_1LE1LD_1RF0RC_0RC1RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_15 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1LA_1RE1RD_1LF0LC_1LB1LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1RA_1LE1LD_1RF0RC_1RB1RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_16 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1RA_0RC1LE_1RF0LG_---1RC_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1LA_0LC1RE_1LF0RG_---1LC_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_17 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1RA_1RC0LE_0LF1LA_1LD1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1LA_1LC0RE_0RF1RA_1RD1RG_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_18 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1RD_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1LD_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_19 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD1LC_1RB0LE_1LG0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD1RC_1LB0RE_1RG0RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_20 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD0LC_1RE0LG_1LF1RA_---1LC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD0RC_1LE0RG_1RF1LA_---1RC_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_21 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LC1RE_1RC0RF_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RC1LE_1LC0LF_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_22 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LC1RE_1RG1RF_0RD1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RC1LE_1LG1LF_0LD1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1005_23 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RE0LD_0LC0RG_0RF1LA_1RE1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LE0RD_0RC0LG_0LF1RA_1LE1LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1005_24 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LF1LD_0LE1LE_1LB0LE_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RF1RD_0RE1RE_1RB0RE_1LA1RG_---0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
