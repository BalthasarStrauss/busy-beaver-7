(* CTL7D_2027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2027) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1LD_1LE1LD_1RF0LE_1RA1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1RD_1RE1RD_1LF0RE_1LA1LG_0LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_01 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LG_0LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_02 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LG_0LE0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_03 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LG_0LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_04 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LG_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_05 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LG_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_06 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LD0RD_1RF0RE_1LB1RB_1RA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0RD0LD_1LF0LE_1RB1LB_1LA---_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2027_07 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LD1LB_1RD1RE_0RC0RF_---0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0RD1RB_1LD1LE_0LC0LF_---0LA_1RE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_08 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RA0RD_---0RE_1LF1RA_1LA---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LA0LD_---0LE_1RF1LA_1RA---_0LE1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RA0RD_---0RE_1LF1RA_1LA---_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LA0LD_---0LE_1RF1LA_1RA---_1RG1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_10 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RD0LD_1LE0LF_0RB1RA_1RD1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LD0RD_1RE0RF_0LB1LA_1LD1RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_11 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RD1LA_1RE1RD_0RF---_0RG0LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LD1RA_1LE1LD_0LF---_0LG0RD_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_12 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RE0LD_1LB0RD_1RB1RF_0RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LE0RD_1RB0LD_1LB1LF_0LA0LC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_13 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RF1LD_0RD1LE_1LB0RA_1RB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LF1RD_0LD1RE_1RB0LA_1LB1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_14 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LA_0RE0RA_---1RF_0RA0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RA_0LE0LA_---1LF_0LA0LG_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_15 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0LA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0RA_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_16 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_0LD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_17 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_18 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_19 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_1RA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_20 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_21 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---0RD_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---0LD_1RE1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_22 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1RA_0LD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_23 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1LA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1RA_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2027_24 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LF_0RA1RE_0LB1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RF_0LA1LE_0RB1RG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
