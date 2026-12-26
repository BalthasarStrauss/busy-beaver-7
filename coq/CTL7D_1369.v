(* CTL7D_1369.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1369) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_00 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD1RB_1LE1LD_1RA0LF_---1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD1LB_1RE1RD_1LA0RF_---1RG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_01 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD1RB_1LE1LD_1RA0LF_---1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1LD1LB_1RE1RD_1LA0RF_---1RG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD---_0RA1LE_1LD1LF_0LG0LE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD---_0LA1RE_1RD1RF_0RG0RE_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD1RE_0RF1LE_1RG1LD_0LC0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD1LE_0LF1RE_1LG1RD_0RC0RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_04 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD0LC_1LE0RE_1LF1LF_1RG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD0RC_1RE0LE_1RF1RF_1LG1RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD0LC_1LE0RE_1LF1LF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD0RC_1RE0LE_1RF1RF_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_06 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD0LC_1LE1RG_0LB0LC_1LD1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD0RC_1RE1LG_0RB0RC_1RD1LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD0LC_1LE1RG_1LF1LF_1LC0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD0RC_1RE1LG_1RF1RF_1RC0LE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_08 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD1RD_1LE1LG_1LF---_0RA1LC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD1LD_1RE1RG_1RF---_0LA1RC_0RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_09 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LG_1RB1LE_1LF1LD_1RA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0RG_1LB1RE_1RF1RD_1LA0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1369_10 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_1LA0LE_1LE0LD_1RD1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LA_1RA0RE_1RE0RD_1LD1LG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_11 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RE_0LF0LE_---1LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LE_0RF0RE_---1RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_12 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RF_0LF0LE_---1LD_0LG0LF_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LF_0RF0RE_---1RD_0RG0RF_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RG_0RA1LE_1LD1LF_0LD0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LG_0LA1RE_1RD1RF_0RD0RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_14 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LA_---0LE_1LB1LE_1RG0LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RA_---0RE_1RB1RE_1LG0RE_0RA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_15 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0LE0LD_1LF1RA_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_0RE0RD_1RF1LA_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_16 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0LE0LD_1LF1RA_1RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_0RE0RD_1RF1LA_1LG---_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_17 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_1RE1LE_0RG0LF_0LD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_1LE1RE_0LG0RF_0RD0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_18 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LD_0LF0LE_---0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RD_0RF0RE_---0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_19 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LD_0LF1LE_---0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RD_0RF1RE_---0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_20 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RA_---0LE_1LB1LE_1RG0LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LA_---0RE_1RB1RE_1LG0RE_0RA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_21 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RA_---0LE_1LB1LE_1RG0LE_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LA_---0RE_1RB1RE_1LG0RE_0RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_22 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RG_1RB1LE_1LF1LD_1RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LG_1LB1RE_1RF1RD_1LA0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_23 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LB_0LE0LF_0RA0LD_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RB_0RE0RF_0LA0RD_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1369_24 : ~halts (TM_from_str "1RB1RA_1RC0RF_1RD0LE_1LE---_0LC1LF_1RG1LE_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1LD0RE_1RE---_0RC1RF_1LG1RE_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
