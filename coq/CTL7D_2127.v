(* CTL7D_2127.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2127) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_00 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LE1LD_0RB1LG_0LF1LE_1RD0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RE1RD_0LB1RG_0RF1RE_1LD0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_01 : ~halts (TM_from_str "1RB1LB_1LC1LD_---0LD_0RE0LA_1RF1LG_1LD1RE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_---0RD_0LE0RA_1LF1RG_1RD1LE_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_02 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LA0LC_---1LE_0RF1LC_1RF0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1RA0RC_---1RE_0LF1RC_1LF0LG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_---0LE_0LF1RC_1RA0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_---0RE_0RF1LC_1LA0RG_0RA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_04 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0LE_1RF1RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0RE_1LF1LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_05 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD0RE_1LD1LA_1RG0LF_0LE1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LC_0LD0LE_1RD1RA_1LG0RF_0RE1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0RD_1RE0LE_1RF1LG_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD0LD_1LE0RE_1LF1RG_1RA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LE_1RE1RD_1RB0LF_1LG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RE_1LE1LD_1LB0RF_1RG0LA_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1LB1RE_1RF0RD_0LF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LG_1RB1LE_1LF0LD_0RF0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LC_0LE0RA_1RF0LE_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RC_0RE0LA_1LF0RE_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD1LE_0RE0LD_0LF0LG_1LA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD1RE_0LE0RD_0RF0RG_1RA1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_11 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LE_---1RE_1LA0LA_0RG1RB_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1RE_---1LE_1RA0RA_0LG1LB_1RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_12 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LD_1RF1LE_---0LC_1LB0LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RD_1LF1RE_---0RC_1RB0RG_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RF1RE_0RB1LB_---1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LF1LE_0LB1RB_---1LG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RG1RE_0LF1LB_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LG1LE_0RF1RB_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_15 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1RE_0RB1LB_---1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1LE_0LB1RB_---1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_16 : ~halts (TM_from_str "1RB1LC_0LC1RD_0RG1LA_0RE1RF_0LA0RC_0RD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0LG1RA_0LE1LF_0RA0LC_0LD0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_17 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LE0LD_1LA0RF_0LF0LB_0RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RE0RD_1RA0LF_0RF0RB_0LG0RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_18 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RF_1LE0LE_1RF0LD_1LF0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LF_1RE0RE_1LF0RD_1RF0LG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_19 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD1LA_1LE0RA_1RB1LF_0LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD1RA_1RE0LA_1LB1RF_0RG0RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_20 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RB_0LE---_1RF1LF_1RB0LA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LB_0RE---_1LF1RF_1LB0RA_0RF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_21 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LF_0RE1RG_1RF0RC_1LA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RF_0LE1LG_1LF0LC_1RA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_22 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_0LE---_1LA1LE_0RA0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RA_0RE---_1RA1RE_0LA0LG_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_23 : ~halts (TM_from_str "1RB1LC_1LA0LB_1RD1LG_1RF1RE_1LA0RC_1LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RB_1LD1RG_1LF1LE_1RA0LC_1RB---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2127_24 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LA_1RE0LG_1RB0RF_1RE1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RA_1LE0RG_1LB0LF_1LE1LD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
