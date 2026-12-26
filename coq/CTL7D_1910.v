(* CTL7D_1910.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1910) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1910_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RE_1RF1LC_---0LD_0RG0RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LE_1LF1RC_---0RD_0LG0LA_0LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1910_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RG_1RE1LB_1LF0RA_0LD0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LG_1LE1RB_1RF0LA_0RD0RB_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RA_1LE1LB_1LB0LD_0RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LA_1RE1RB_1RB0RD_0LG---_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_03 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RG_1LE1LD_0LA0RB_1LD0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LG_1RE1RD_0RA0LB_1RD0LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_04 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1LA_1LE1LG_1LB0LD_1RC0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1RA_1RE1RG_1RB0RD_1LC0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_05 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1LD0RB_0LA---_1LC1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1LA_1RD0LB_0RA---_1RC1RG_0RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_06 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1LE1LE_1LB0LD_0RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1LA_1RE1RE_1RB0RD_0LB1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_07 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD---_1RG1LE_1RF0LB_0RA0RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD---_1LG1RE_1LF0RB_0LA0LD_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_08 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD---_1RG1LE_1RF0LB_0RA0RD_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD---_1LG1RE_1LF0RB_0LA0LD_1RG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_09 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0LC_1RA0LB_1LA1LB_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0RC_1LA0RB_1RA1RB_1LG---_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_10 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RA_0LF1LE_0LG0LD_0RA0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LA_0RF1RE_0RG0RD_0LA0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_11 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RD_1RA1LE_1LA0LD_1RG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LD_1LA1RE_1RA0RD_1LG0LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_12 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RF_---0LB_1LF1LB_1RA0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LF_---0RB_1RF1RB_1LA0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_13 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RG_1LB1RD_0LF0LD_1RA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LG_1RB1LD_0RF0RD_1LA0LB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_14 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1LA_1RA0LC_0RD0RB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1RA_1LA0RC_0LD0LB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_15 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RA_---1LB_0LB0LF_0RA1RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1LA_---1RB_0RB0RF_0LA1LG_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_16 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RG_1LB1RD_0LF0LD_1RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1LG_1RB1LD_0RF0RD_1LA0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_17 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD---_1LB0RF_0LB1LE_0RE0RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD---_1RB0LF_0RB1RE_0LE0LG_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_18 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RA_1LB0LA_0LD1LF_1LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LA_1RB0RA_0RD1RF_1RG0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1910_19 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RA_1RE0RE_1LB0LB_0RG---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LA_1LE0LE_1RB0RB_0LG---_1LC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_20 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RE_1LE0RA_1LC0LB_0RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LE_1RE0LA_1RC0RB_0LG---_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_21 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RG_1LB1RD_0LF0LD_1RA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LG_1RB1LD_0RF0RD_1LA0LB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_22 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LF_1LB1LG_1LD1LE_0RF1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1RF_1RB1RG_1RD1RE_0LF1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_23 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LE_0LD0RC_1LB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RB0RE_0RD0LC_1RB1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1910_24 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LE_0LD0RC_1LD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RB0RE_0RD0LC_1RD1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
