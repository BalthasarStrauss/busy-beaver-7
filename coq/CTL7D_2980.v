(* CTL7D_2980.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2980) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RG_0LE0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LG_0RE0RC_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RE_1LE0LE_1RA0LA_0LE0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LE_1RE0RE_1LA0RA_0RE0RB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_02 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0LG_1RE1LD_1LB0RD_0LC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0RG_1LE1RD_1RB0LD_0RC0LA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RC_0LD1RE_1LA1RD_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD1LC_0RD1LE_1RA1LD_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2980_04 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_1LD0RE_1LB0LF_1LE1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_1RD0LE_1RB0RF_1RE1RA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_05 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_0LG0LE_1LA1RC_1RD0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_0RG0RE_1RA1LC_1LD0RC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_06 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LA1RD_0RB0RE_0LF0RC_1RC---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1RC_1RA1LD_0LB0LE_0RF0LC_1LC---_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_07 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1LD_1RE0LA_1RF0RE_1LD0LA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_0LC1RD_1LE0RA_1LF0LE_1RD0RA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_08 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_09 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1RD_1RE---_1RF0LG_1RC0RE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RE1LD_1LE---_1LF0RG_1LC0LE_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_10 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LD_1RE0LE_1RF1LB_1LA0LG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RD_1LE0RE_1LF1RB_1RA0RG_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1RD_0RE1RB_1LF0LA_1LG1LB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1LD_0LE1LB_1RF0RA_1RG1RB_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_12 : ~halts (TM_from_str "1RB1LG_0LC0RF_0LD1LC_1RE0LC_1LF---_0RG1LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_0RD1RC_1LE0RC_1RF---_0LG1RA_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2980_13 : ~halts (TM_from_str "1RB1LG_0LC1RG_0RE1LD_1LC0LC_1RG1RF_---0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LG_0LE1RD_1RC0RC_1LG1LF_---0LA_1LF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0LC_1RE1LD_1RA1RF_1RG0RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0RC_1LE1RD_1LA1LF_1LG0LD_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_15 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1LG_1LE1RB_1LG0LF_1LA---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1RG_1RE1LB_1RG0RF_1RA---_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2980_16 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RA_1LE---_1LA1LF_0LA1LE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LA_1RE---_1RA1RF_0RA1RE_1RF0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_17 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1RE1RC_1LF1LE_0LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1LE1LC_1RF1RE_0RA0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_18 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LD_1LE0RB_1RB0LF_1LC1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RD_1RE0LB_1LB0RF_1RC1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_19 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD0LD_1RE1LG_1LF0LB_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD0RD_1LE1RG_1RF0RB_1LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_20 : ~halts (TM_from_str "1RB1LG_1LC---_1RD0LC_0RE0RC_1RF1LC_1RA1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LD0RC_0LE0LC_1LF1RC_1LA1LF_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_21 : ~halts (TM_from_str "1RB1LG_1LC0LE_0RD1LD_1LB1LE_0LF0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0LD1RD_1RB1RE_0RF0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LF1LD_0LE1LB_0LC0LG_1LA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RF1RD_0RE1RB_0RC0RG_1RA1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_23 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LD1RD_1RB1LE_0LF1LD_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RD1LD_1LB1RE_0RF1RD_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2980_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF0LD_0RA0LG_0RC0RB_0LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF0RD_0LA0RG_0LC0LB_0RA0LB_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
