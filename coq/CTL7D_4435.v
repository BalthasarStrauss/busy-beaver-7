(* CTL7D_4435.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4435) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_00 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LB_0LE0LG_1LF0LF_1LG1RA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0RD1RB_0RE0RG_1RF0RF_1RG1LA_1LB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4435_01 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1LE1LD_1LA0LF_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_1RE1RD_1RA0RF_1RF0RG_0RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_02 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LE_1LB0LC_1RF0LG_0RF0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RE_1RB0RC_1LF0RG_0LF0RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_03 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LC_1LF0LB_0RE0RD_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD1RC_1RF0RB_0LE0LD_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE1LE_0LA1RB_0LA1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE1RE_0RA1LB_0RA1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_05 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RB_1LE0RG_1LF0LE_0LG0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0LB_1RE0LG_1RF0RE_0RG0RE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_06 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_1LA0RB_0LF0RE_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_1RA0LB_0RF0LE_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_07 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LF0LD_1RD0RE_1LC0LG_---1LA_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RF0RD_1LD0LE_1RC0RG_---1RA_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_08 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RB1LD_0RE---_1LF0LC_1RG1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LB1RD_0LE---_1RF0RC_1LG1RA_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_09 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LD0LD_1RE---_0RE1RF_1LG0LB_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RD0RD_1LE---_0LE1LF_1RG0RB_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_10 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RC0LD_1RE---_0RE0RF_1LG0LB_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LC0RD_1LE---_0LE0LF_1RG0RB_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LC_1LF0LE_1RG1RF_0RD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RC_1RF0RE_1LG1LF_0LD0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4435_12 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LD0RC_1LE1RA_1LA0LC_---0RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RD0LC_1RE1LA_1RA0RC_---0LG_1LB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RG_0LD1LE_1LF0LE_1RB---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0LG_0RD1RE_1RF0RE_1LB---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LF1LA_0RB---_0LA0RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_1RF1RA_0LB---_0RA0LA_0LD1LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_15 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LE_0LD1LE_0LC1RG_1RC---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RE_0RD1RE_0RC1LG_1LC---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_16 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RD_1LG0RE_0LA0RF_1LD1LB_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LD_1RG0LE_0RA0LF_1RD1RB_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_17 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD---_1RE1LA_1LD1RG_0LA1RF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD---_1LE1RA_1RD1LG_0RA1LF_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_18 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RG0RD_0RE---_1LA1LE_0RB0RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1LG0LD_0LE---_1RA1RE_0LB0LA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_19 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA1LD_---0LB_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA1RD_---0RB_1LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_20 : ~halts (TM_from_str "1RB0RB_0RC0RB_1RD0RF_1LE---_0LA1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_1LD0LF_1RE---_0RA1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_21 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LG_1RE---_0RE0RF_1LA0LC_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RG_1LE---_0LE0LF_1RA0RC_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_22 : ~halts (TM_from_str "1RB0RB_1LB1LC_0LD0LC_0RE0LA_1RF0RF_1RC0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_0RD0RC_0LE0RA_1LF0LF_1LC0LG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_23 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RG1RB_1LD0LE_1LF---_0LC1LE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LG1LB_1RD0RE_1RF---_0RC1RE_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4435_24 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RG_1LE1LB_0LE1LF_0LB0LF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1LG_1RE1RB_0RE1RF_0RB0RF_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
