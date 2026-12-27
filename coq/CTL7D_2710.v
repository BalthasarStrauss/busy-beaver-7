(* CTL7D_2710.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2710) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LE_1LC0RA_0LF0RC_0LA1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RE_1RC0LA_0RF0LC_0RA1RA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RA_0LE0RB_0LA1LF_1LE---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0LA_0RE0LB_0RA1RF_1RE---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LD_1LD1LA_1RG1RF_1RA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0RD_1RD1RA_1LG1LF_1LA0RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_03 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD1LC_0RE1RA_1RF0RB_1LC---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD1RC_0LE1LA_1LF0LB_1RC---_0RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_04 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LE_1LF0RB_1LF0LA_1RF0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD0RE_1RF0LB_1RF0RA_1LF0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RG1LD_1RE0LC_---0RF_0LA1RC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LG1RD_1LE0RC_---0LF_0RA1LC_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_06 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF1RD_1LA0LE_---0RB_1LD1RC_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF1LD_1RA0RE_---0LB_1RD1LC_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE0LD_1LC0LG_1RF0LC_0RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE0RD_1RC0RG_1LF0RC_0LA0LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE1LD_1RB0LG_1RF1RB_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LE1RD_1LB0RG_1LF1LB_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1RE0LD_1LE1RF_1RD0LC_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1LE0RD_1RE1LF_1LD0RC_0RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF0RB_1LE1LA_0RC---_1LA0LC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF0LB_1RE1RA_0LC---_1RA0RC_1RC0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LD_0RB1LA_0RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RD_0LB1RA_0LD---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LA1LD_0RB1LA_0RC---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_1RA1RD_0LB1RA_0LC---_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1RE1LA_1RA0LE_1LC1RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1LE1RA_1LA0RE_1RC1LF_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_14 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0RC_0LE1RA_1LA0LF_0LD1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1LD0LC_0RE1LA_1RA0RF_0RD1RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_15 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RD1RB_1LE0RG_1LF---_1LA1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0LD1LB_1RE0LG_1RF---_1RA1RA_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_16 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LD0LC_0RE0RG_1LA1RF_0RD---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RD0RC_0LE0LG_1RA1LF_0LD---_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_17 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD0RE_0RB0LC_1RF---_0RB0RD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD0LE_0LB0RC_1LF---_0LB0LD_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2710_18 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LC_1LC1RE_---0RF_0LD1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD1RC_1RC1LE_---0LF_0RD1LA_1RA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_19 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0RD_1LA0RE_0LF0LA_1RD---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0LD_1RA0LE_0RF0RA_1LD---_1LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE0RB_0LA0LF_---0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE0LB_0RA0RF_---0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_22 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_---1LB_1LD0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_---1RB_1RD0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_23 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RF_1LA0LE_0LC0LD_1RB---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LF_1RA0RE_0RC0RD_1LB---_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2710_24 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RB_---1LE_0LG1LB_0RA0LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LB_---1RE_0RG1RB_0LA0RD_0LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
