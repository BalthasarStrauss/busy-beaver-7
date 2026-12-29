(* CTL7D_6433.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6433) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_00 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1RC_0LB1LE_0RB1RG_1RG1RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0RD1LC_0RB1RE_0LB1LG_1LG1LA_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_01 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RE_1RC0LF_1RA0LG_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LE_1LC0RF_1LA0RG_0LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_02 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RG_1LD1LE_0LF1RA_0LE1RB_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD0LG_1RD1RE_0RF1LA_0RE1LB_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_03 : ~halts (TM_from_str "1RB---_0RC1LG_0LD---_1RE0LE_1LE0LF_0LF1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0RD---_1LE0RE_1RE0RF_0RF1LA_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_0RE1RD_0RF0RB_1LG1LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RG1RA_0LE1LD_0LF0LB_1RG1RF_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1LD_1LC0LG_1RA0RF_1RD0LB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RE1RD_1RC0RG_1LA0LF_1LD0RB_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RA_0RC0LE_1RA0LF_1RG0LD_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LA_0LC0RE_1LA0RF_1LG0RD_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RF_1LD0LE_0LE1RA_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LF_1RD0RE_0RE1LA_1RG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_0LF1LB_0RE0RD_1RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LC_0RF1RB_0LE0LD_1LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RC0LE_0RD0LD_1RB0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_0LC0RE_0LD0RD_1LB0RG_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_10 : ~halts (TM_from_str "1RB---_1RC1LF_1LD---_1LD0LE_0LE1RA_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD---_1RD0RE_0RE1LA_0LG0LF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_11 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LE_1LD0RC_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RE_1RD0LC_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6433_12 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_13 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RA_1LE1RB_1LB0LF_0RA0LE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LA_1RE1LB_1RB0RF_0LA0RE_0LB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_14 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA0RF_1RD0RB_0RG1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA0LF_1LD0LB_0LG1RG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_15 : ~halts (TM_from_str "1RB0LA_1LB1RC_0RG0RD_1RE0RF_1LE0LA_0RC0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_0LG0LD_1LE0LF_1RE0RA_0LC0RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_16 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD1LE_1LA1RE_1LF---_0RC0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD1RE_1RA1LE_1RF---_0LC0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_17 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD1RA_1LE0RD_1LF0RD_0LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD1LA_1RE0LD_1RF0LD_0RE0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_18 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RF_0LE1LG_---1RF_1LD1RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LF_0RE1RG_---1LF_1RD1LC_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_19 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RG_0LE1LF_---1RC_1LA1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LG_0RE1RF_---1LC_1RA1LG_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_20 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RG_1LE1LF_---1LF_1LA1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LG_1RE1RF_---1RF_1RA1LG_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_21 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LG_0RD1RE_1LF1RB_1LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RG_0LD1LE_1RF1LB_1RG1RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_22 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RG_0RD1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0LE1LG_0LD1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_23 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD---_0RD1RE_1LF1RG_0LD1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD---_0LD1LE_1RF1LG_0RD1RG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6433_24 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD1LC_0RE0LB_1RE0RF_0LA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD1RC_0LE0RB_1LE0LF_0RA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
