(* CTL7D_2092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2092) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RF0LD_1RE1LE_1RD0LC_1RA1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LF0RD_1LE1RE_1LD0RC_1LA1LC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LC1LD_1LE0RA_1LF---_0LG0LC_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RC1RD_1RE0LA_1RF---_0RG0RC_1LG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_1RE---_0RB1RF_0RA1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_1LE---_0LB1LF_0LA1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_1RE---_0RB1RF_0RF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_1LE---_0LB1LF_0LF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LC_0RE0LC_1RA1RF_0RE1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RC_0LE0RC_1LA1LF_0LE1LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LC_0RE0LC_1RA1RF_0RE1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RC_0LE0RC_1LA1LF_0LE1LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1RE0LB_---0RF_1RA1RF_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1LE0RB_---0LF_1LA1LF_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA0LD_1RE0LF_0RC---_0LB0RF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA0RD_1LE0RF_0LC---_0RB0LF_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA0LD_1RE1LE_1RF0LC_---0RG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA0RD_1LE1RE_1LF0RC_---0LG_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_---1RE_1LF1LA_0LB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA1LD_---1LE_1RF1RA_0RB0RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LA1RE_0RF1RG_---0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RA1LE_0LF1LG_---0RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RA1RE_0RF1RG_---0LD_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LA1LE_0LF1LG_---0RD_0RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RA1RE_0RF1RG_---0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LA1LE_0LF1LG_---0RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RA1RE_0RF1RG_---1RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LA1LE_0LF1LG_---1LB_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RE1RE_0RF1RG_---1RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LE1LE_0LF1LG_---1LB_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_15 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LC_1RD0RE_1LA1RF_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RC_1LD0LE_1RA1LF_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_0LB0LF_0LC1RA_---1LD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_0RB0RF_0RC1LA_---1RD_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_17 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_0LC0LF_1RA0RD_0RB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_0RC0RF_1LA0LD_0LB1RD_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_18 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_1LB1RF_---1RD_0LA0RA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_1RB1LF_---1LD_0RA0LA_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_1LB1RF_---1RD_0RD0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_1RB1LF_---1LD_0LD0LA_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_20 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_1RA1LC_---1RF_1LD0RD_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_1LA1RC_---1LF_1RD0LD_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_21 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_0LB1LG_---0RF_1LA1RF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_0RB1RG_---0LF_1RA1LF_0RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_22 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_0LE0LD_0RF1RA_1RA---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_0RE0RD_0LF1LA_1LA---_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_1RB0LB_1RA0RF_1RE0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_1LB0RB_1LA0LF_1LE0LD_---1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2092_24 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1LB_1RE1LD_0RF0LC_1RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_0RD1RB_1LE1RD_0LF0RC_1LA0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
