(* CTL7D_692.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 692) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_00 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1LA_1LF0RG_1RF1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1RA_1RF0LG_1LF1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_01 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1RA_1LF1RE_0LG0LA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1LA_1RF1LE_0RG0RA_0RA1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_02 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LG_0LC1LF_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RG_0RC1RF_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_03 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LG_0LC1LG_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RG_0RC1RG_0LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_04 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF1LG_0LC1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF1RG_0RC1RF_0LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_05 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LG_0RE1LF_1LC0RF_0LC1LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RG_0LE1RF_1RC0LF_0RC1RF_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_06 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LG_0RE1LF_1LC1RG_0LC1LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RG_0LE1RF_1RC1LG_0RC1RF_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_07 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_08 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_09 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_10 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_11 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_12 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_13 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_14 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD---_0LE1RA_1RF1LE_0LD1LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD---_0RE1LA_1LF1RE_0RD1RG_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_15 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE0LF_1LC1LB_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE0RF_1RC1RB_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_16 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE1LF_1LC1LB_1RA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE1RF_1RC1RB_1LA0LG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_17 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE1LF_1LC1LB_1RA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE1RF_1RC1RB_1LA1LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_18 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE1RB_0LF1LB_1RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE1LB_0RF1RB_1LA1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_19 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE1RB_1LC1LB_1LG---_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE1LB_1RC1RB_1RG---_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_20 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD0RE_1LE0LE_1RA1LC_1RG---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD0LE_1RE0RE_1LA1RC_1LG---_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_21 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD---_1RE0LG_1RF1RD_0LD1RA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD---_1LE0RG_1LF1LD_0RD1LA_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_22 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RG_0LE---_0LF1LE_1LB1RD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LG_0RE---_0RF1RE_1RB1LD_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_23 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RF_1LE1RE_1LB0LD_---1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LF_1RE1LE_1RB0RD_---1LG_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_692_24 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RG_1LE1RB_1RF1LC_0RD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LG_1RE1LB_1LF1RC_0LD1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
