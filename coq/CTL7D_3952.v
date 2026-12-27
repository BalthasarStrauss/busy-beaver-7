(* CTL7D_3952.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3952) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_00 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA1LD_0RE1LC_1RA1LF_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA1RD_0LE1RC_1LA1RF_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_1LE0LA_0LC1LG_0RB---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_1RE0RA_0RC1RG_0LB---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RC0LD_0RE1LA_0LF---_1RA1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LC0RD_0LE1RA_0RF---_1LA1RD_1RF0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LF1LA_1RE1LA_1RF0RC_1RA---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RF1RA_1LE1RA_1LF0LC_1LA---_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3952_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC---_1LA0LB_1RG1RE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC---_1RA0RB_1LG1LE_0LB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_05 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LD1LA_1RE---_0LB1RF_0RE1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RD1RA_1LE---_0RB1LF_0LE1LF_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3952_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RD1RC_1LE1LG_1LF---_0RB0RF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LD1LC_1RE1RG_1RF---_0LB0LF_1RD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_1LE0RB_0RA0LF_0LB0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_1RE0LB_0LA0RF_0RB0RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_08 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0RE---_1LC1RF_0LA0RA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RC_0LE---_1RC1LF_0RA0LA_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LE_1LE0RF_0LF1LC_0RC0LA_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RE_1RE0LF_0RF1RC_0LC0RA_0RB1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_10 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE0RG_0LA0LC_1LE1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LF_1RE0LG_0RA0RC_1RE1LA_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_11 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LC0RD_1LA0RE_0LF0LA_1RD---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RC0LD_1RA0LE_0RF0RA_1LD---_1LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LD_1LA1LC_1RA1RF_---0RA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RD_1RA1RC_1LA1LF_---0LA_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_13 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RA_1LA0LD_0RF---_1LF1RC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LA_1RA0RD_0LF---_1RF1LC_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_14 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_15 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD0LA_1LE1LD_1RA0LF_---1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD0RA_1RE1RD_1LA0RF_---1RG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_16 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD0LB_1LE---_1RA0LF_0RG1LE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD0RB_1RE---_1LA0RF_0LG1RE_0RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_17 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LA_---0LE_1LA0LE_1LG1RF_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RA_---0RE_1RA0RE_1RG1LF_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_18 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RB_1LB1LE_0LD0LF_0LE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0LB_1RB1RE_0RD0RF_0RE---_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_19 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD0LB_1RE0RF_1LB1RA_0RA---_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1LD0RB_1LE0LF_1RB1LA_0LA---_0RB0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RG0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LG0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE---_1RC1LF_1LA1LE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE---_1LC1RF_1RA1RE_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_22 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE0LD_1LE0RF_1RA1RD_1LG1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE0RD_1RE0LF_1LA1LD_1RG1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_23 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_0LE1LF_1RF---_1LF1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_0RE1RF_1LF---_1RF1RC_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3952_24 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RE1LD_1LC0LA_---0RB_1RG1LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1LE1RD_1RC0RA_---0LB_1LG1RC_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
