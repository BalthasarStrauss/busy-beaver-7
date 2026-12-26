(* CTL7D_1550.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1550) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_00 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD0LA_1LD1LB_1LC0LF_---1LG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0LD0RA_1RD1RB_1RC0RF_---1RG_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_01 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD0LA_1LD1LB_1LC0LF_---1LG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0LD0RA_1RD1RB_1RC0RF_---1RG_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_02 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD0LA_1LD1LB_1LC0LF_---1LG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0LD0RA_1RD1RB_1RC0RF_---1RG_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_03 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD0LA_1LD1LB_1LC0LF_---1LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0LD0RA_1RD1RB_1RC0RF_---1RG_1LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_04 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RA_1RE1LF_1RF1LE_0RG0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1RD1LA_1LE1RF_1LF1RE_0LG0RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_05 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RF_1LB0LF_1LA0RC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1RD1LF_1RB0RF_1RA0LC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_06 : ~halts (TM_from_str "1RB1RD_0RC0LF_0LD1RD_0RE0RF_1LF1RG_1LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_0RD1LD_0LE0LF_1RF1LG_1RB0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_07 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0LE_1LE0LB_1RA0LC_0RG1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD0RE_1RE0RB_1LA0RC_0LG1LF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_08 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_09 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0RF_0RE1RA_1LF---_0LG1LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1LD0LF_0LE1LA_1RF---_0RG1RF_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_10 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0RF_1RE1RA_1LC---_0LG1LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1LD0LF_1LE1LA_1RC---_0RG1RF_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_11 : ~halts (TM_from_str "1RB1RD_0RC0LG_0LC1RD_1RE0RG_1LF0RF_---1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RG_0RC1LD_1LE0LG_1RF0LF_---1RB_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_12 : ~halts (TM_from_str "1RB1RD_0RC0LG_1RD0RA_0RE0RF_1LF0LB_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RG_1LD0LA_0LE0LF_1RF0RB_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_13 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RF_1LE0LG_0LF0LC_0RB1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0RD1LF_1RE0RG_0RF0RC_0LB1RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_14 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0LA_1LE0LG_---1LF_1LG0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1RD0RA_1RE0RG_---1RF_1RG0RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_15 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LD_1RE0LG_1LF1LB_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD0RD_1LE0RG_1RF1RB_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_16 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LD_1RE1LG_1LF1LB_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD0RD_1LE1RG_1RF1RB_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_17 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LE_1LC1RF_1LA0LC_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD0RE_1RC1LF_1RA0RC_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_18 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD1LD_1LC0LE_1LF1LA_---0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD1RD_1RC0RE_1RF1RA_---0RG_1RD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_19 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_20 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_21 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LF1LD_0LG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD0LA_0RE---_1RF1RD_0RG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_22 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0RE---_1LG1LF_0LE0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD0LA_0LE---_1RG1RF_0RE0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_23 : ~halts (TM_from_str "1RB1RD_0RC0RC_1RD0RE_1LE1RG_---1LF_1LC0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LC_1LD0LE_1RE1LG_---1RF_1RC0RG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1550_24 : ~halts (TM_from_str "1RB1RD_0RC0RC_1RD1LC_1LE1RG_---1LF_1LC0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LC_1LD1RC_1RE1LG_---1RF_1RC0RG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
