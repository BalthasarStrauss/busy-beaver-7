(* CTL7D_1699.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1699) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LD_1RB1LA_0RG1RF_1RB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RD_1LB1RA_0LG1LF_1LB0LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB1LD_1LA0LE_1LF1RC_1RG1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB1RD_1RA0RE_1RF1LC_1LG1RD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LB0RD_1LA1LD_---0RC_1RG1LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RB0LD_1RA1RD_---0LC_1LG1RD_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RC_0LE0LA_1LD1LG_1RD0LG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LC_0RE0RA_1RD1RG_1LD0RG_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE1RA_0RG1LF_0LA0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE1LA_0LG1RF_0RA0RE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD1LB_1RE1LA_1RF0RB_1LG0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD1RB_1LE1RA_1LF0LB_1RG0RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_07 : ~halts (TM_from_str "1RB0LF_1RC0LE_0LD0LA_---0RE_1RF1RA_0LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0RD0RA_---0LE_1LF1LA_0RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_08 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_0LB1RA_---1LF_1LG1LA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LB_0RB1LA_---1RF_1RG1RA_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_09 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1LG_1LE1LD_0RA0LC_1RE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1RG_1RE1RD_0LA0RC_1LE1LB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RD_1RA0LE_1LD0LE_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LD_1LA0RE_1RD0RE_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_1LA0LD_1RC1RG_1RF1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_1RA0RD_1LC1LG_1LF1RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1LC_0LE0RA_1LG1LF_1LA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1RC_0RE0LA_1RG1RF_1RA0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LA_1RE1LG_0LF---_1LA1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RA_1LE1RG_0RF---_1RA1RC_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_14 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RG_1LB---_0RA0LF_0LE0LB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LG_1RB---_0LA0RF_0RE0RB_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_15 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0RA_1LE0RC_1RB0LD_1LG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD0LA_1RE0LC_1LB0RD_1RG1RC_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_16 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RD_1RF0LE_1LD1LE_0RA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0RD0LD_1LF0RE_1RD1RE_0LA0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_17 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RA_1RE1RC_1LA1LE_---1LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD0LA_1LE1LC_1RA1RE_---1RG_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_18 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD0RG_0LC0RE_1LF1RB_1LA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD0LG_0RC0LE_1RF1LB_1RA0RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_19 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RA_1RG1LE_0LD1RA_0RB0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LA_1LG1RE_0RD1LA_0LB0RD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_20 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RA_0LA1LE_---1LC_1LF0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LA_0RA1RE_---1RC_1RF0RG_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_21 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_1LB0LE_---0LC_1LA1LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LA_1RB0RE_---0RC_1RA1RF_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_22 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0RF0LE_---1RF_1LA0RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_0LF0RE_---1LF_1RA0LB_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_23 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RF1RD_0RE1RB_1LC1RD_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0LF1LD_0LE1LB_1RC1LD_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1699_24 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1LE_1RE0LA_0RF1RA_1LG1RD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0RD1RE_1LE0RA_0LF1LA_1RG1LD_0RC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
