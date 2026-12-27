(* CTL7D_3334.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3334) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_00 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RF0LD_0LC1LE_1RA0LB_1RG---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RC_1LF0RD_0RC1RE_1LA0RB_1LG---_0LE1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_01 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LG1RD_1LE1RB_---1LF_1LB0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RG1LD_1RE1LB_---1RF_1RB0RG_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_02 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RF1LD_---0LE_1RC0LC_1LG0LB_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1LF1RD_---0RE_1LC0RC_1RG0RB_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_03 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LA1RD_1LE1LG_0LC0LE_0LG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1RA1LD_1RE1RG_0RC0RE_0RG---_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_04 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LG0RD_1LE0RA_1LF0LA_---0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0RG0LD_1RE0LA_1RF0RA_---0RC_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_05 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RB1LD_---0RE_0RA1LF_0LG0RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LB1RD_---0LE_0LA1RF_0RG0LG_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_06 : ~halts (TM_from_str "1RB1RC_1LB1LA_0RA0LD_0LF1LE_1RA0LC_0RG0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RA_0LA0RD_0RF1RE_1LA0RC_0LG0RC_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3334_07 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD0LC_1LA0LB_0RA0RF_1RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1RD0RC_1RA0RB_0LA0LF_1LG---_1LD0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_08 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RD0LD_0LE1RF_1LF1LE_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LD0RD_0RE1LF_1RF1RE_1LA0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LF1RD_0RG1LE_1RC0LB_1LE1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RF1LD_0LG1RE_1LC0RB_1RE1RC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_10 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RA0LD_1LE0LG_0LF1LB_0LG---_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1LA0RD_1RE0RG_0RF1RB_0RG---_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_11 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA1LD_0LE0RF_1RC1LD_0RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LA1RD_0RE0LF_1LC1RD_0LG0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_12 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RA1LD_0LE0RF_1RC1LD_1RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LA1RD_0RE0LF_1LC1RD_1LG0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3334_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LD1LB_0LE1LF_1RF0LG_1RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0RD1RB_0RE1RF_1LF0RG_1LA0RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA0RF_1RA0LG_---1LB_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA0LF_1LA0RG_---1RB_1LG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_15 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LD1LB_1LE0RA_1RF1RD_---1RD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0RD1RB_1RE0LA_1LF1LD_---1LD_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_16 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0RD_---0LB_1LF1RE_1LD1LB_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE0LD_---0RB_1RF1LE_1RD1RB_1RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_17 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_0LE1LC_1LF1RB_0RB---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RB_0RE1RC_1RF1LB_0LB---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3334_18 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF0LD_1RE1LG_0RA---_1LD0RC_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RC_1LF0RD_1LE1RG_0LA---_1RD0LC_1RB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_19 : ~halts (TM_from_str "1RB1RC_1LC1RB_1RE0LD_1LA0LC_0RF1RG_0RA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_1LE0RD_1RA0RC_0LF1LG_0LA1RB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_20 : ~halts (TM_from_str "1RB1RC_1LC1RC_1LE1RD_0RE0RB_---0LF_1RG0LA_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1RE1LD_0LE0LB_---0RF_1LG0RA_0LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_21 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_22 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0LF1LE_0RC0LE_1LE1LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_0RF1RE_0LC0RE_1RE1RF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_23 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RA_0LE1LE_0LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LA_0RE1RE_0RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3334_24 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
