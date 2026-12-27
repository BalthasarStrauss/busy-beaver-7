(* CTL7D_5669.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5669) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_00 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1LE0LA_1RF1LB_0LE0RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1RE0RA_1LF1RB_0RE0LF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_01 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RA_1LE0LF_1LD0RC_0LF1RB_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LA_1RE0RF_1RD0LC_0RF1LB_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_1RB0LE_0RE1LB_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LA_1LB0RE_0LE1RB_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_03 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RC_1LE1RB_0LD1LF_0LA1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LC_1RE1LB_0RD1RF_0RA1RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RF_0LE0LD_0RF0LC_0RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD1LF_0RE0RD_0LF0RC_0LA0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_0RG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_0LG1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG0LD_0LE0LC_0RF1LD_0RB0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG0RD_0RE0RC_0LF1RD_0LB0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LE0LC_0RF1LD_0RB1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RE0RC_0LF1RD_0LB1LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_08 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1LC_1RE0LC_1RF0RA_0RG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1RC_1LE0RC_1LF0LA_0LG---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_09 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD---_1LE0RG_0LE1RA_0RG0RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD---_1RE0LG_0RE1LA_0LG0LD_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_10 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RE_0LE---_1LA1RE_1LG0LA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0LE_0RE---_1RA1LE_1RG0RA_1RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_11 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0RF_1LE1LA_0LD1LA_---1RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0LF_1RE1RA_0RD1RA_---1LG_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_12 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LF0RD_0RE---_1LC0RC_1RD1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RF0LD_0LE---_1RC0LC_1LD1RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_13 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RD0LB_1LA1RE_0RF1RD_---0LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_0LD0RB_1RA1LE_0LF1LD_---0RG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_14 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LA1LF_1LE0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RA1RF_1RE0RG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_15 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA0LF_0LG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE0RD_1RA0RF_0RG0RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_16 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_1RB0RE_1RG0LF_1RA1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_1LB0LE_1LG0RF_1LA1LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_17 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE---_0RE1RB_0RC0LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE---_0LE1LB_0LC0RG_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_18 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0RA_1LE1RD_1LG1LF_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0LA_1RE1LD_1RG1RF_1LG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_19 : ~halts (TM_from_str "1RB1LC_1LC0RE_---0LD_0RE0LG_1RF0RA_1LG1RE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_---0RD_0LE0RG_1LF0LA_1RG1LE_0RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_20 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_1LE0LG_0LF---_1RG0RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RF1RD_1RE0RG_0RF---_1LG0LG_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_21 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_0LE0LF_0RF---_0RB1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_0RE0RF_0LF---_0LB1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_22 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LF0LD_0LE---_0RB0LF_1RE1LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1RF0RD_0RE---_0LB0RF_1LE1RE_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_23 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_1LE1LG_0LE1RA_1LG1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_0LD0LC_1RE1RG_0RE1LA_1RG1RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5669_24 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LC_1LA1RE_---0LF_0RB1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RC_1RA1LE_---0RF_0LB1RF_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
