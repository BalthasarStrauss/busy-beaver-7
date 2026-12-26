(* CTL7D_1246.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1246) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0RB0LE_0LA1RE_1LA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0LB0RE_0RA1LE_1RA0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LC_1LE---_0RE1LA_1LC0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RC_1RE---_0LE1RA_1RC0RE_1RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_0RE0RF_1LB---_1LC1LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RF_0LE0LF_1RB---_1RC1RA_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_1RE0RF_0LF---_1LC1LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RF_1LE0LF_0RF---_1RC1RA_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LF_1RE0RF_1RF---_1LC1LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RF_1LE0LF_1LF---_1RC1RA_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_05 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE0RF_1LB0RG_0LA0LF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1LE0LF_1RB0LG_0RA0RF_0RG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_06 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1RG_1RE0RF_1LB0LD_0LA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1LG_1LE0LF_1RB0RD_0RA0RF_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_07 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1RG_1RE0RF_1LB1RC_0LA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1LG_1LE0LF_1RB1LC_0RA0RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_08 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0LG_1RE1LD_1LB0RD_0LC0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0RG_1LE1RD_1RB0LD_0RC0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_09 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0LG_1RE1LD_1LB0RD_0LC0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0RG_1LE1RD_1RB0LD_0RC0LG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0RC_1RE0LA_0LF0RG_0RB1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1LD0LC_1LE0RA_0RF0LG_0LB1RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_11 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LB_1LE1RG_---0LB_0RE0LA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1LD1RB_1RE1LG_---0RB_0LE0RA_0RG0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RG_0LD1RE_1LA1RE_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0LG_0RD1LE_1RA1LE_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_13 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RG_0LE1RD_1LA1RE_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0LG_0RE1LD_1RA1LE_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_14 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_0RG1LE_1LF1RA_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_0LG1RE_1RF1LA_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_15 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RE_1LA0LD_1RA0RC_---0LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD1LE_1RA0RD_1LA0LC_---0RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_16 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RF_0LB1LE_---0LF_1RG0LD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD1LF_0RB1RE_---0RF_1LG0RD_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_17 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0LA_1LE1RG_---0LB_0LB1LC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD0RA_1RE1LG_---0RB_0RB1RC_0LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1246_18 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0LA_1RE0RC_0LB0RG_1RD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD0RA_1LE0LC_0RB0LG_1LD0RF_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_19 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0LC_1LE1RF_1RG0LB_0RE0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD0RC_1RE1LF_1LG0RB_0LE0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_20 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RD_0RE1RB_1RF0LG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD0LD_0LE1LB_1LF0RG_1RA0RA_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_21 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD0LB_1RE0LA_0LF1LA_1RG1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD0RB_1LE0RA_0RF1RA_1LG1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_22 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD1RE_1LA1RC_1LG1RD_0LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD1LE_1RA1LC_1RG1LD_0RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_23 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RG_1LE0RC_0LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0LG_1RE0LC_0RA---_1RG1LF_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1246_24 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LG_1LE0RC_0LA---_1RC0LB_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1RG_1RE0LC_0RA---_1LC0RB_0RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
