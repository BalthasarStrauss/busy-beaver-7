(* CTL7D_2885.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2885) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_0LC0RD_0RF1RG_1LA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_0RC0LD_0LF1LG_1RA1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_01 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LB_1LB1RE_1RF0RD_1RG0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RB_1RB1LE_1LF0LD_1LG0LC_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_02 : ~halts (TM_from_str "1RB0LA_1LC1LG_0RE1LD_1LC0LF_1RF1RE_1LB0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_0LE1RD_1RC0RF_1LF1LE_1RB0LC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_03 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LA_0LG0RE_1LE1RF_1RA0RE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RA_0RG0LE_1RE1LF_1LA0LE_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LA0LD_1RE1LC_0RB1RF_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RA0RD_1LE1RC_0LB1LF_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0RA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0LA1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_06 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LE0LD_1RF1LE_0RB1RF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RE0RD_1LF1RE_0LB1LF_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_07 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RF_1RG0LE_0LF0LA_0RD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LF_1LG0RE_0RF0RA_0LD0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_08 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD0RE_1RE1LG_1RF---_1LA1RD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0LD0LE_1LE1RG_1LF---_1RA1LD_1RB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LE0LD_0LF1LE_0LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RE0RD_0RF1RE_0RG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_10 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD0RB_1RE---_1LF1RG_1LB0LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_1LD0LB_1LE---_1RF1LG_1RB0RF_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_11 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RD_1RG1LE_1RG1RB_0LB0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LD_1LG1RE_1LG1LB_0RB0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_12 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_1RF1LE_1RF0LB_---0RA_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_1LF1RE_1LF0RB_---0LA_0RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_13 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD0RG_0RE1RD_0LF0LC_1LF1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_0LD0LG_0LE1LD_0RF0RC_1RF1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_14 : ~halts (TM_from_str "1RB0LB_0LB1RC_1LD0RG_0RE0LC_---1RF_1LG1RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1RD0LG_0LE0RC_---1LF_1RG1LA_1LE1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_15 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_1LE---_0LA1LF_1RG1LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_1RE---_0RA1RF_1LG1RE_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_16 : ~halts (TM_from_str "1RB0LB_1LA0RC_0LD0RA_1LE1RG_---1LF_1RG0LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_0RD0LA_1RE1LG_---1RF_1LG0RG_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_17 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD0LC_1RE0RF_0RA1RF_0RG---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_1LD0RC_1LE0LF_0LA1LF_0LG---_0RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_18 : ~halts (TM_from_str "1RB0LB_1LC0LD_---0RB_1LE0LF_1RF0LA_1RG0RE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_---0LB_1RE0RF_1LF0RA_1LG0LE_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_19 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA0LA_0LD1RF_0RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_0LA0RA_0RD1LF_0LG1LD_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD0LD_1LA0RF_1RF---_0RC0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD0RD_1RA0LF_1LF---_0LC0LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_21 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_1LE0LC_0LF0LG_0RA---_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_1RE0RC_0RF0RG_0LA---_1LG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_22 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1RD_---0RB_0LG0LF_1LA1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1LD_---0LB_0RG0RF_1RA1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_23 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1LB0RF_---0RD_1RD0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_1RB0LF_---0LD_1LD0RG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2885_24 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1RB1LB_0RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1LB1RB_0LG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
