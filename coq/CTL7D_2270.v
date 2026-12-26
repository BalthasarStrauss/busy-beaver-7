(* CTL7D_2270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_00 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LC_1LE1LD_1RF0LE_0LD1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1RC_1RE1RD_1LF0RE_0RD1LG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2270_01 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LF_1LE0RF_---1LB_0RG1RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1LD0RF_1RE0LF_---1RB_0LG1LF_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1LE1LE_1LB0LD_0RB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1LA_1RE1RE_1RB0RD_0LB1LG_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_---1LE_1LB0LB_0RB1RC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LA_---1RE_1RB0RB_0LB1LC_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0LE_0LE---_1LA1LG_1RB1LE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0RE_0RE---_1RA1RG_1LB1RE_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_05 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RD_1RG1LB_1RB0LF_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0LD_1LG1RB_1LB0RF_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_06 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RA_1LA0LD_1LF0RC_0LG---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LA_1RA0RD_1RF0LC_0RG---_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_07 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LA_1RA0LE_1LG1LD_1LB---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RA_1LA0RE_1RG1RD_1RB---_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_08 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0LA_0LF0RE_---1LC_1RB0LB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD0RA_0RF0LE_---1RC_1LB0RB_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_09 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1LF_0RG0LE_1LD1LA_0RD0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD1RF_0LG0RE_1RD1RA_0LD0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_10 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RF_1LE0LD_1LA1LC_---1RB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1LD0LF_1RE0RD_1RA1RC_---1LB_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_11 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE1RG_1LC1RA_1RA0LC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE1LG_1RC1LA_1LA0RC_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_12 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RF1LD_1LE---_0LB0LE_1RF0LA_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RG_1LF1RD_1RE---_0RB0RE_1LF0RA_0LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_13 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RF1LD_1LE1RD_1RB0LF_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LB_0LF1RD_1RE1LD_1LB0RF_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_14 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1LD_1LE1LA_0LC1LE_---1RC_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0LA1RD_1RE1RA_0RC1RE_---1LC_0RF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_15 : ~halts (TM_from_str "1RB1RG_0LC1LG_0RA1LD_1LE0LC_0RF1LC_---0RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0LA1RD_1RE0RC_0LF1RC_---0LB_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2270_16 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RF1LE_1LA0RE_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LF1RE_1RA0LE_1LA0RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2270_17 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LA1LD_0LC0LA_1RF0LF_---0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1RA1RD_0RC0RA_1LF0RF_---0LA_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_18 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_1LE0LC_1RA1RD_1LC1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_1RE0RC_1LA1LD_1RC1LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_19 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RD_1LE---_1RF0LB_1LE1LA_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LD_1RE---_1LF0RB_1RE1RA_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_20 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_21 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0LG_1LE0LD_0LF0RD_1RA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD0RG_1RE0RD_0RF0LD_1LA1RD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_22 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1RC_0RE1RA_0LF---_0LA0LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1LC_0LE1LA_0RF---_0RA0RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_23 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2270_24 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
