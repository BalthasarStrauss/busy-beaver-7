(* CTL7D_4455.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4455) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_00 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0RD_1LA0LD_1LF0RB_0RB0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0LD_1RA0RD_1RF0LB_0LB0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1LD1RE_0LA1LF_1LE0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0LG_1RD1LE_0RA1RF_1RE0RF_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RG_1LD0LE_1LF1LD_0LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LG_1RD0RE_1RF1RD_0RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0RB1LF_1RA0LE_0LG0LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RC1RD_0LB1RF_1LA0RE_0RG0RF_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LA_0RD1RE_1LE0LC_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RF1RA_0LD1LE_1RE0RC_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1RD_0RB0LD_1LD0RF_1LG0LC_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA1LD_0LB0RD_1RD0LF_1RG0RC_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1LA0LD_0LF0RF_1RG0RB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1RA0RD_0RF0LF_1LG0LB_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4455_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LG0LE_0RC1LA_0RD0LF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RG0RE_0LC1RA_0LD0RF_0RC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RE0LE_0LE1LF_0LC1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LE0RE_0RE1RF_0RC1RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_0RB0LE_0LE1LF_0LA0LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LG_0LB0RE_0RE1RF_0RA0RF_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_10 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LA0RE_1LB---_0LD1RF_0RG0LA_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RA0LE_1RB---_0RD1LF_0LG0RA_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_11 : ~halts (TM_from_str "1RB0LC_0LA0LE_0RD0RB_1LE1LC_0LF1LA_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RE_0LD0LB_1RE1RC_0RF1RA_1LG---_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_0RF1LE_---1LF_1LA0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RC_0LF1RE_---1RF_1RA0LG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_13 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RE1LA_1LA0LC_1RF1RG_1LD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0LE1RA_1RA0RC_1LF1LG_1RD0RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LD1LE_0LC1RF_0RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_0RD1RE_0RC1LF_0LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_15 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0LF_0LD1LE_0RB---_0LC1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0RF_0RD1RE_0LB---_0RC1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_16 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RA_1LC0RD_1LF---_0LA1RG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LA_1RC0LD_1RF---_0RA1LG_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_17 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LD1LC_0RE1LF_1RA0LG_1RE0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0RD1RC_0LE1RF_1LA0RG_1LE0LF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_18 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD1RG_0LD0LE_1LF---_0LA1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD1LG_0RD0RE_1RF---_0RA1RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_0LE1RG_0LF1LE_1LA0LA_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_0RE1LG_0RF1RE_1RA0RA_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4455_20 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LB_0RD0RE_1LF0LB_0LF1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LD1RB_0LD0LE_1RF0RB_0RF1RG_1RB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_21 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD1RC_1LE1RF_0LE0LA_0RB---_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0RD1LC_1RE1LF_0RE0RA_0LB---_0LF0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_22 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1RE1LA_0RF1LC_1LE1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1LE1RA_0LF1RC_1RE1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_23 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_0LB1LG_1RA0LG_---0LE_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_0RB1RG_1LA0RG_---0RE_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4455_24 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA1LD_---0LB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA1RD_---0RB_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
