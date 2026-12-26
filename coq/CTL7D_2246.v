(* CTL7D_2246.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2246) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RG_0RD1LE_1LF1RE_1LG1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LG_0LD1RE_1RF1LE_1RG1RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_0LE1LF_0RF0LD_1RC1LD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LA_0RE1RF_0LF0RD_1LC1RD_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_0RE0RB_1LF1LF_1LB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD1LA_0LE0LB_1RF1RF_1RB0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_03 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1RA_0LE0LD_1RF0RC_1LB---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1LA_0RE0RD_1LF0LC_1RB---_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RA_---1LE_1LG1LF_1LA0LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LA_---1RE_1RG1RF_1RA0RC_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_05 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LD_1RE0LC_1RD0RF_1RA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RD_1LE0RC_1LD0LF_1LA1RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RE_1LE1RC_---0LF_1RA1LF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0LE_1RE1LC_---0RF_1LA1RF_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_07 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RA_1RC0LE_1RF0LF_1RC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LA_1LC0RE_1LF0RF_1LC1RE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_08 : ~halts (TM_from_str "1RB0RG_1RC1LG_0LD1LF_0LD1LE_1RA0RC_0LG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_0RD1RF_0RD1RE_1LA0LC_0RG---_1LE1RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_09 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RB_1LF0LE_1LD1LF_0RB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LB_1RF0RE_1RD1RF_0LB0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_0RD1RG_1LE---_1RF1LE_0RA1LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_0LD1LG_1RE---_1LF1RE_0LA1RG_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_1RA0LC_0LF1LD_1LD---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_1LA0RC_0RF1RD_1RD---_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_1RE0LD_0LF---_1LB1LF_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_1LE0RD_0RF---_1RB1RF_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0RC_0LE0LA_1LA0LE_1LF1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD0LC_0RE0RA_1RA0RE_1RF1RD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_14 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LA0LD_1RE0LE_0RF0LG_1LC1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RA0RD_1LE0RE_0LF0RG_1RC1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_15 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1LD_0LE0LG_1RF0RD_1RA1RE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_---1RD_0RE0RG_1LF0LD_1LA1LE_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_16 : ~halts (TM_from_str "1RB1LA_0LC1LC_---1LD_1RE0LG_1LA0RF_1RE1LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RC_---1RD_1LE0RG_1RA0LF_1LE1RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_17 : ~halts (TM_from_str "1RB1LA_0LC1LC_1RE1LD_1RE0LF_1LA0RC_1LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RC_1LE1RD_1LE0RF_1RA0LC_1RA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_18 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LE1LD_1LE1LC_0RF1LG_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_0RE1RD_1RE1RC_0LF1RG_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_19 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD0LF_1RE---_1RF0RG_1LA0RC_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1LD0RF_1LE---_1LF0LG_1RA0LC_1RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_20 : ~halts (TM_from_str "1RB1LA_0RC0LC_1RD0LA_1RE1RG_0RF---_1LG1RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_1LD0RA_1LE1LG_0LF---_1RG1LD_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_21 : ~halts (TM_from_str "1RB1LA_0RC0LE_0RD1RF_1LD1LE_1RB0LA_---1RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_0LD1LF_1RD1RE_1LB0RA_---1LG_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_22 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1RE1RF_0LA1LE_0RG1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1LE1LF_0RA1RE_0LG1LC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_23 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LA_1LG1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RA_1RG1RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2246_24 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_1LF1LC_1RB1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_1RF1RC_1LB1RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
