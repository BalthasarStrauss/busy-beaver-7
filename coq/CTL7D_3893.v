(* CTL7D_3893.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3893) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_00 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_01 : ~halts (TM_from_str "1RB1RF_0RC1LA_1LD1RA_1LE1LA_0RA0LD_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1RD1LA_1RE1RA_0LA0RD_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_0RE0LA_1RE1LD_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_0LE0RA_1LE1RD_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_03 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD0LB_1LE0LG_0RA1RE_0RE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD0RB_1RE0RG_0LA1LE_0LE0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_04 : ~halts (TM_from_str "1RB1RF_1LC0LD_---0LD_1RE0LE_0RF1LB_1LG1RE_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_---0RD_1LE0RE_0LF1RB_1RG1LE_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_05 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RA0LD_1RE0LE_1RB1LD_1RC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1LA0RD_1LE0RE_1LB1RD_1LC0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_0LE---_0RA0LG_1LE1RE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_0RE---_0LA0RG_1RE1LE_1LA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1RE0RB_1LF0LG_0RD0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1LE0LB_1RF0RG_0LD0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_1LE1RC_0LC0LE_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_1RE1LC_0RC0RE_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_1LB0LA_0RA0LA_0RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_1RB0RA_0LA0RA_0LA0LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_10 : ~halts (TM_from_str "1RB1RF_1LC1LA_0RD0LB_---1LE_0RA1LB_1LB0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0LD0RB_---1RE_0LA1RB_1RB0LG_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_11 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_0RE0LB_0RG1RA_1LB0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_0LE0RB_0LG1LA_1RB0LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_12 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_0RE1RA_0RG0RA_1LB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_0LE1LA_0LG0LA_1RB0LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1RD0LB_1LF1LD_1RG0RF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_---0RD_1LD0RB_1RF1RD_1LG0LF_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RB0LD_0LE1LG_1LA1LE_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0LB0RD_0RE1RG_1RA1RE_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG---_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG---_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_16 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG1RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_17 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LD_1RA0RE_0LC---_1LG0RF_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RA0RD_1LA0LE_0RC---_1RG0LF_0RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_18 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LE1LA_1LG1RC_1LA0LC_0RD0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RE1RA_1RG1LC_1RA0RC_0LD0LA_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_1LG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_1RG0LC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_20 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB0LD_1LE0LB_0RA0LC_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LB0RD_1RE0RB_0LA0RC_1LA0LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_1RE0LG_1RA0LD_1RC---_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE0RD_1LE0RG_1LA0RD_1LC---_1LF1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE0LD_1LC1LC_1RA0LC_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RE0RD_1RC1RC_1LA0RC_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_23 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3893_24 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LF0RD_1LF0RE_1RC0LC_1LE0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RF0LD_1RF0LE_1LC0RC_1RE0LA_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
