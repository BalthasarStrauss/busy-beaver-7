(* CTL7D_2693.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2693) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_00 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RB_1LE1RG_1LF0LE_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD0LB_1RE1LG_1RF0RE_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RF_1RC1LE_1LD0LC_1LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LF_1LC1RE_1RD0RC_1RC1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_02 : ~halts (TM_from_str "1RB1RA_1RC1LG_1RD1RD_1LE0LA_---1LF_1LB0LC_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1LD1LD_1RE0RA_---1RF_1RB0RC_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_03 : ~halts (TM_from_str "1RB1RB_0RC0LF_0LD1RD_0RE0RF_1LF1RG_1LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_0RD1LD_0LE0LF_1RF1LG_1RB0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_04 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE0LB_---1LF_1RF0RG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE0RB_---1RF_1LF0LG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_05 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LA_1RA1LF_0LC0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RA_1LA1RF_0RC0RG_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LA_1RA1LG_1RA1LG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RA_1LA1RG_1LA1RG_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_07 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1LC_0LC1LC_0RG1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1RC_0RC1RC_0LG1LA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_08 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RF_1LF0LE_---0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD0LF_1RF0RE_---0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_09 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_10 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_11 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0LB_0LE0LD_1RE1LF_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0RB_0RE0RD_1LE1RF_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_12 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD1RF_1RA0LE_1RB0LD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD1LF_1LA0RE_1LB0RD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_13 : ~halts (TM_from_str "1RB1RC_0LC1LE_1LE1LD_1LA0LE_1RF1LC_0RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RE_1RE1RD_1RA0RE_1LF1RC_0LD0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE1RD_1LG1LF_0LE0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE1LD_1RG1RF_0RE0RE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_15 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RE_1LE1LD_1RG1LF_0LE0LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LE_1RE1RD_1LG1RF_0RE0RF_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_16 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LE1LG_1LF1LE_1RD0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1LA_0RE1RG_1RF1RE_1LD0RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_17 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD0RG_0LE0LF_0RG1LA_0LD---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1RD0LG_0RE0RF_0LG1RA_0RD---_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LA1RD_1LE1LG_0LC0LE_1RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RA1LD_1RE1RG_0RC0RE_1LG---_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_19 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LD_0LE0RF_1RC1LD_---1RG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RD_0RE0LF_1LC1RD_---1LG_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_20 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RD1RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1LD1LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_21 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LD0RD_1LG1RE_1LF0RA_---1LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0RD0LD_1RG1LE_1RF0LA_---1RD_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_22 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LE0LD_0LC1LD_1RF0LF_0RB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0RE0RD_0RC1RD_1LF0RF_0LB0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_23 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD1LB_1RA0RE_0LA1RD_0LG1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1LD1RB_1LA0LE_0RA1LD_0RG1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2693_24 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LE_0RB1LA_0LD0LC_0RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RE_0LB1RA_0RD0RC_0LG1LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
