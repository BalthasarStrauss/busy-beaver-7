(* CTL7D_857.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 857) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RB0LD_1LB1LF_1LG1RA_1LD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LB0RD_1RB1RF_1RG1LA_1RD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LD0LC_1LE1RB_1RA1RD_0LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RD0RC_1RE1LB_1LA1LD_0RG---_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LA1RD_0RB1LE_---0LF_1RD0LD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RA1LD_0LB1RE_---0RF_1LD0RD_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_0RG0LB_1RB1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_0LG0RB_1LB1LD_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RF1LD_1RE0LC_1LA1LE_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1LF1RD_1LE0RC_1RA1RE_1LG0LB_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_05 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LE_1LE0RA_1LC1LF_1LE1RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD1RE_1RE0LA_1RC1RF_1RE1LG_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_06 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RG_---0LE_0LF1RC_1RA0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LG_---0RE_0RF1LC_1LA0RC_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RG_---0LE_0LF1RC_1RA0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LG_---0RE_0RF1LC_1LA0RC_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LD_1LE0RE_1LF0LE_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD1RD_1RE0LE_1RF0RE_1LA0RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_09 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RC_1RE0LB_0RC0RA_---1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LC_1LE0RB_0LC0LA_---1LG_0LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_10 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RA_1LE0LD_1RB1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1LA_1RE0RD_1LB1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_11 : ~halts (TM_from_str "1RB0RF_1RC1RB_0RD0LE_0LE1RA_1LC1LE_0RE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_0LD0RE_0RE1LA_1RC1RE_0LE0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_857_12 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RB_0LA1LE_0RG0LA_1LE0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LB_0RA1RE_0LG0RA_1RE0LE_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_13 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE0LD_0RC1LB_1RA1RF_1LB---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE0RD_0LC1RB_1LA1LF_1RB---_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_14 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1LC_1LA0LF_1RA1LA_1RB0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RD1RC_1RA0RF_1LA1RA_1LB0RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_15 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_0RF0LB_1LG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_0LF0RB_1RG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_16 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RC1LB_0LB1RE_1RF0RD_0LB1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1LC1RB_0RB1LE_1LF0LD_0RB1LA_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_17 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LA1LD_0LC0LE_1LD0RF_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RA1RD_0RC0RE_1RD0LF_1RE1LB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_18 : ~halts (TM_from_str "1RB0RG_0LC1RF_---1RD_1LE0LE_1LF1LD_1RG0RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---1LD_1RE0RE_1RF1RD_1LG0LC_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_857_19 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_0RE1LF_0LG1RC_1LD0LE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_0LE1RF_0RG1LC_1RD0RE_0RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_20 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF0RG_1RG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF0LG_1LG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_21 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1LA_1RE0LC_1RF0RD_1LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1RA_1LE0RC_1LF0LD_1RC0LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_857_22 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LA_1RE0RD_1LB0RA_0LB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RA_1LE0LD_1RB0LA_0RB0RE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_23 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_1LE1LA_1RF0LD_---0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD1LA_1RE1RA_1LF0RD_---0LG_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_857_24 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD---_1LB0RF_0LB1LG_1LG0RA_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD---_1RB0LF_0RB1RG_1RG0LA_0RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
