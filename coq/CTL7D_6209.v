(* CTL7D_6209.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6209) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_01 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD1RA_0RE0LG_1RG1RF_1RD---_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD1LA_0LE0RG_1LG1LF_1LD---_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_0RD1RE_1LC1RB_---1LG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0LF_0LD1LE_1RC1LB_---1RG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD0RB_1RE1LE_1LF1LA_---0LG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD0LB_1LE1RE_1RF1RA_---0RG_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RF_0LA0LE_1LA0RC_0RG1RE_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LF_0RA0RE_1RA0LC_0LG1LE_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_05 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0LB_1RE0RE_1LF0RD_0RC0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0RB_1LE0LE_1RF0LD_0LC0RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_06 : ~halts (TM_from_str "1RB0LC_1RC1LC_1RD1LG_0LE1LD_0RF1LE_---1RA_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1LD1RG_0RE1RD_0LF1RE_---1LA_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_07 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0RD_1LG1LF_0LA---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0LD_1RG1RF_0RA---_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_08 : ~halts (TM_from_str "1RB0LD_1LB0LC_1RD1LA_0RE0LB_0RF0RE_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1LD1RA_0LE0RB_0LF0LE_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RB_1LB1RE_1LD0RC_0LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LB_1RB1LE_1RD0LC_0RA1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB1LE_0RC0LG_0LA0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RB1RE_0LC0RG_0RA0LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_0LG1RE_0LF0RB_---0LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_0RG1LE_0RF0LB_---0RC_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_12 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RA_1LA0RG_1LF1RC_---1LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LA_1RA0LG_1RF1LC_---1RD_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LG_1LA1LD_1LF---_0RA0RG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0RG_1RA1RD_1RF---_0LA0LG_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_14 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RC_1RE0LG_1LA0RF_1RD---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LC_1LE0RG_1RA0LF_1LD---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_15 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LG_0LD0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RG_0RD0LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_16 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RA1LD_1RE0LC_---0LA_1RF0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0LA1RD_1LE0RC_---0RA_1LF0LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1LD_0RE0LC_1LA0RB_0LG---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1RD_0LE0RC_1RA0LB_0RG---_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_1RB0LE_1LA1LA_0LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_1LB0RE_1RA1RA_0RD1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_19 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RF_0LE---_1LA0RG_1LB1LD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LF_0RE---_1RA0LG_1RB1RD_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_20 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1RD_0RB0LE_1LA1LF_1RB---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1LD_0LB0RE_1RA1RF_1LB---_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_21 : ~halts (TM_from_str "1RB0LG_1LC---_0RA1RD_1LE0RD_0RC1LF_0LF0LA_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0LA1LD_1RE0LD_0LC1RF_0RF0RA_0LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RB1LD_1RE0LE_---1LF_1LA0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LB1RD_1LE0RE_---1RF_1RA0RC_1RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_23 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_0RE---_1LA1LF_1LG0LC_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_0LE---_1RA1RF_1RG0RC_0LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6209_24 : ~halts (TM_from_str "1RB0RA_1LC1LD_---0LD_1LE1RA_1RF0LG_1RB0RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_---0RD_1RE1LA_1LF0RG_1LB0LE_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
