(* CTL7D_4111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1RE1LF_1LD1RB_0LG0LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_---1LD_1LE1RF_1RD1LB_0RG0RD_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_01 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---0LF_1LG1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---0RF_1RG1LA_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD0RB_1LE0LD_0LF1LE_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RD0LB_1RE0RD_0RF1RE_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_03 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_1LE0LC_1RF0LB_1RD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_1RE0RC_1LF0RB_1LD1RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE1LA_1RB0LF_1LE0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE1RA_1LB0RF_1RE0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_1LE0LE_1RB0LD_1RB0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LA_1RE0RE_1LB0RD_1LB0RA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1RC_1RE1RA_1LB---_0LA0LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1LC_1LE1LA_1RB---_0RA0RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_07 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD0LC_1LE0LB_1RA0LF_1LC1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_0RD0RC_1RE0RB_1LA0RF_1RC1LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_08 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LC0RB_0LE0LA_1LA0LF_0LE1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RC0LB_0RE0RA_1RA0RF_0RE1RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_09 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_10 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_11 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LD0LC_0RD0LE_1RE1RF_0RA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RD0RC_0LD0RE_1LE1LF_0LA---_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4111_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LF0RD_1LC1LE_1RF1LD_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RF0LD_1RC1RE_1LF1RD_1LG0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_1LE0LE_1RF0LC_1RC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LA0RD_1RE0RE_1LF0RC_1LC0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD0RC_0LE---_1LF0LC_1LA0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RD0LC_0RE---_1RF0RC_1RA0RF_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_15 : ~halts (TM_from_str "1RB1RG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_1RE---_0RB1RF_0RA1RG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_1LE---_0LB1LF_0LA1LG_0RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_17 : ~halts (TM_from_str "1RB1RG_1LC1LF_---1LD_1LE0LA_1LF1LF_1RG0LB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_---1RD_1RE0RA_1RF1RF_1LG0RB_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_18 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RF0LD_0LE0LB_1RA0RF_1LB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LF0RD_0RE0RB_1LA0LF_1RB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_19 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LD_1LF0RB_1RB---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RD_1RF0LB_1LB---_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_20 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LD0LB_0LE0RE_1RA1RF_1LG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1RD0RB_0RE0LE_1LA1LF_1RG1LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_21 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LD1LC_1RE0LD_1LF0LF_---0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RD1RC_1LE0RD_1RF0RF_---0LG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RE_1LF0LC_0RF0LD_1RA1LD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LE_1RF0RC_0LF0RD_1LA1RD_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4111_24 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_1LD0RA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_1RD0LA_1RA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
