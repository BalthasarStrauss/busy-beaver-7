(* CTL7D_5208.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5208) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_00 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RF_1LE1LD_---1LF_0LA0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD0LF_1RE1RD_---1RF_0RA0RG_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RG_0LE---_1LF1LE_1LA0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LG_0RE---_1RF1RE_1RA0RA_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5208_02 : ~halts (TM_from_str "1RB1RD_1LB1RC_1LE1LD_1RF1LE_0RA0LC_---0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1RE1RD_1LF1RE_0LA0RC_---0LG_1RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_0LF1LF_0RG0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_0RF1RF_0LG0RE_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_04 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LF0LD_1RA0LE_0LG0RC_0RE---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_1RF0RD_1LA0RE_0RG0LC_0LE---_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_05 : ~halts (TM_from_str "1RB1RD_1LC0LE_---0RA_1RE1RC_1LF1LF_1RC1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_---0LA_1LE1LC_1RF1RF_1LC1RG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_06 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LF0RA_1RE0RF_1RC1LG_---1LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RF0LA_1LE0LF_1LC1RG_---1RE_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_---0RA_1LE1RE_1RC0LF_1LG0LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_---0LA_1RE1LE_1LC0RF_1RG0RA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE1LA_1RC0RC_1LF1LE_---1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LE1RA_1LC0LC_1RF1RE_---1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_09 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE0RE_0RG1RA_0LD1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_1LE0LE_0LG1LA_0RD1RB_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_10 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE0RE_1RG1RA_0LD1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_1LE0LE_1LG1LA_0RD1RB_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5208_11 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_1RE0LF_0RA1RF_0RE1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RB_1LE0RF_0LA1LF_0LE1LE_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LE_0RF0LC_1LC0LA_1RA1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RE_0LF0RC_1RC0RA_1LA1LG_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_13 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC0RD_1RA0LE_0LF---_1RA1LB_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC0LD_1LA0RE_0RF---_1LA1RB_1LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_14 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD0RA_0RE1LE_1RB0LF_0LD0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD0LA_0LE1RE_1LB0RF_0RD0RE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_15 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD---_1RE0RA_1LF0LE_0LG1LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1LD---_1LE0LA_1RF0RE_0RG1RF_1LC1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_16 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD0RE_0LE0RF_0LB1LE_1RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1LD0LE_0RE0LF_0RB1RE_1LE1LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_17 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1LE_1LC---_0LD0LB_0RF0LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA1RE_1RC---_0RD0RB_0LF0RG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_18 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RD_0LA0LG_1LF1LE_---1LD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LD_0RA0RG_1RF1RE_---1RD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_19 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LA_---0LA_0RF0RG_1LF1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LD1RA_---0RA_0LF0LG_1RF1RG_1LD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_20 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_0RC1RF_---1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_0LC1LF_---1LG_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_21 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_1LC1RF_---1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_1RC1LF_---1LG_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0LG1RF_0RC---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0RG1LF_0LC---_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0LG1RF_0RC---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0RG1LF_0LC---_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5208_24 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RD0LF_0RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LD0RF_0LC1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
