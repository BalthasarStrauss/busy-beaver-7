(* CTL7D_1274.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1274) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LD_1LD0LA_0RF0RG_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RD_1RD0RA_0LF0LG_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_01 : ~halts (TM_from_str "1RB1LB_0RC1LC_1RD1RA_0RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1LD1LA_0LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_02 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD0RA_0RG1RA_1RF1LE_0LD0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LD0LA_0LG1LA_1LF1RE_0RD0LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_03 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RF0LD_1LA0LG_---1RD_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LF0RD_1RA0RG_---1LD_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_04 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RF0RE_0LF1RG_1RA---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LF0LE_0RF1LG_1LA---_1LC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_05 : ~halts (TM_from_str "1RB1LB_1LC1LE_---0LD_1RA1LF_0RF0LB_1LD1RG_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_---0RD_1LA1RF_0LF0RB_1RD1LG_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LG_1RE---_1RF0RG_1LB0RD_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RG_1LE---_1LF0LG_1RB0LD_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_07 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RB_0LE0LD_0RF0LA_1RF1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LB_0RE0RD_0LF0RA_1LF1RB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_08 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD0RD_1RF0LE_1LC0LB_0RG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD0LD_1LF0RE_1RC0RB_0LG0LB_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_09 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RE_1RB1LE_0RG1LC_1RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LE_1LB1RE_0LG1RC_1LA0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_10 : ~halts (TM_from_str "1RB1LB_1RC1LE_1RD0RF_1LB---_1RB0LA_1LD1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1LD0LF_1RB---_1LB0RA_1RD1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_11 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1LE_0RA1RF_0RB1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1RE_0LA1LF_0LB1RG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_13 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD0LA_0RB1LE_1LA1RF_0RG1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD0RA_0LB1RE_1RA1LF_0LG1LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_14 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0LG_1RF1RG_1LA0RC_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0RA1LD_0LE0RG_1LF1LG_1RA0LC_0LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_15 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LA0LD_1LC0LG_---0RF_0RD1RF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RE_1RA0RD_1RC0RG_---0LF_0LD1LF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_16 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD1LA_1LE0RA_0RA0LF_1LG1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD1RA_1RE0LA_0LA0RF_1RG1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1274_17 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LF_0RE0RA_1LF---_1LC1RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD0RF_0LE0LA_1RF---_1RC1LG_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1274_18 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD1RB_1LE0RA_1LF0LD_1LC0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD1LB_1RE0LA_1RF0RD_1RC0LE_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_19 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RA0LD_1RE0LC_1RF---_1RB0RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LA0RD_1LE0RC_1LF---_1LB0LG_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_20 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1RE1LF_1RB1RB_1RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1LE1RF_1LB1LB_1LB1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_21 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_1LA0LE_1RA1RF_0RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_1RA0RE_1LA1LF_0LG0LA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_22 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LF_---1LE_1RA1LE_1RB0LA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RF_---1RE_1LA1RE_1LB0RA_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_23 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LG_---1LB_1LD1RF_0RE1RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD1RG_---1RB_1RD1LF_0LE1LB_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1274_24 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LF_0LE0LD_0RB1RC_1LG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RF_0RE0RD_0LB1LC_1RG0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
