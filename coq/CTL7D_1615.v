(* CTL7D_1615.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1615) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RA0RD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LA0LD_0RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RA0RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LA0LD_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RA1LA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LA1RA_0RF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RA1LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LA1RG_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_0LE---_1LA0LG_0RG0RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RG0RD_0RE---_1RA0RG_0LG0LD_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LB_0RA---_1LG0RA_1RA1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RB_0LA---_1RG0LA_1LA1LC_0RA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0RF_0RC0LG_---1RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0LF_0LC0RG_---1LA_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0RF_0RC1LF_---0LG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0LF_0LC1RF_---0RG_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LC_1RA0LG_0RD0LB_0RC---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RC_1LA0RG_0LD0RB_0LC---_1RD1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_0RB---_1LF0LB_1RG0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE0RD_0LB---_1RF0RB_1LG0RE_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LC1LA_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_1RC1RA_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LC1LA_1LD0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_1RC1RA_1RD0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA1LD_1LE0LB_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA1RD_1RE0RB_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_0RE0LC_1LF---_1RG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_0LE0RC_1RF---_1LG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_1LB0LA_0RA0RG_---0LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_1RB0RA_0LA0LG_---0RE_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_15 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_1RE0LC_1LF---_1RG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_1LE0RC_1RF---_1LG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_16 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_1RE0LC_1RB---_1RG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_1LE0RC_1LB---_1LG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_17 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD1LD_1RA0LC_1LB0RC_---0RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD1RD_1LA0RC_1RB0LC_---0LG_0RA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE1LD_0LE---_0RA1LF_0LC0RG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE1RD_0RE---_0LA1RF_0RC0LG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_19 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE1LD_0LE---_0RA1LF_0LC0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE1RD_0RE---_0LA1RF_0RC0LG_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_1RE0LC_1LF---_1RG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LG0RD_1LE0RC_1RF---_1LG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_21 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_1LE---_1LF0LB_1RG0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LG1RD_1RE---_1RF0RB_1LG0RE_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_22 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LB_0RE1RA_1LF1RD_1LD0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD0RB_0LE1LA_1RF1LD_1RD0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_23 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD1LC_0LE0LD_0LF0LC_1RF0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD1RC_0RE0RD_0RF0RC_1LF0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1615_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD1LC_0LE0LD_1LF1RA_1RF0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD1RC_0RE0RD_1RF1LA_1LF0LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
