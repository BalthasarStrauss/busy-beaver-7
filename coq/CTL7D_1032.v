(* CTL7D_1032.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1032) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_0LB0LF_---0RB_0LG0LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_0RB0RF_---0LB_0RG0RC_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_01 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RE0RD_1LA1LA_1LF0RG_1LD---_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0LE0LD_1RA1RA_1RF0LG_1RD---_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1032_02 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RA1LD_0LE0LC_1LF0RF_1RG---_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1LA1RD_0RE0RC_1RF0LF_1LG---_0RD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_03 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LD1LC_0RE0LA_---0LF_0RA0RD_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RD1RC_0LE0RA_---0RF_0LA0LD_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0LC_1RE0LC_0RC1RF_1LG0RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0RC_1LE0RC_0LC1LF_1RG0LA_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_05 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RC_1RC1LE_1RF1LA_---0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LC_1LC1RE_1LF1RA_---0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_06 : ~halts (TM_from_str "1RB0LG_1RC0LB_1RD---_1RE1RE_1RF0LA_1LG0RA_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1LD---_1LE1LE_1LF0RA_1RG0LA_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RA_1LD0LE_1RB0LF_1LE0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LA_1RD0RE_1LB0RF_1RE0RE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1LA1RE_0LA1LE_---1LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1RA1LE_0RA1RE_---1RB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RB_1RE---_0LF1LE_0RF1LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LB_1LE---_0RF1RE_0LF1RA_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RB_1RE---_1LF0LA_0RE1LE_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LB_1LE---_1RF0RA_0LE1RE_1LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_0LE0LC_0LA0LF_1LC1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_0RE0RC_0RA0RF_1RC1LB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_1LG1LE_---1LA_1RB0LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_1RG1RE_---1RA_1LB0RA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1RC0LB_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1LC0RB_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_1RD1RF_1LE1RA_1LF0LE_0LA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1LD1LF_1RE1LA_1RF0RE_0RA0RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_15 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0LF_1LE0RA_---0LC_1LA1LC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0RF_1RE0LA_---0RC_1RA1RC_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_16 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1032_17 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RG_0RE0RA_1LF---_1LG1RG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LG_0LE0LA_1RF---_1RG1LG_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_18 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_---1LB_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_---1RB_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_19 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0RF---_1LF1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0LF---_1RF1RC_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RG1LD_1LE0LE_0RF---_1LF1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LG1RD_1RE0RE_0LF---_1RF1RB_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_21 : ~halts (TM_from_str "1RB0RA_1LC0LA_0RD1LD_1LE0LF_1LB---_1RC0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_0LD1RD_1RE0RF_1RB---_1LC0RG_0RD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_22 : ~halts (TM_from_str "1RB0RA_1LC0LA_0RG0LD_1RD0RE_1LF0LC_1LE---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_0LG0RD_1LD0LE_1RF0RC_1RE---_0RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RG1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1032_24 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LA_0LE1LD_1RF---_1RB1LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1RA_0RE1RD_1LF---_1LB1RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
