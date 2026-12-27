(* CTL7D_3667.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3667) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3667_00 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0LG_1LE0RA_1RD1LF_0RC0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD0RG_1RE0LA_1LD1RF_0LC0RC_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_01 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RG_1LC1RE_1RA0LF_1LC---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA0LG_1RC1LE_1LA0RF_1RC---_1LC0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3667_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_0LE1LD_1RA1RF_1RG1LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_0RE1RD_1LA1LF_1LG1RA_1LE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_03 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LG_0LE1LB_1LB0RF_1LD---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RG_0RE1RB_1RB0LF_1RD---_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_04 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD0LE_1RE1RF_1LC0LE_1RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_1LD0RE_1LE1LF_1RC0RE_1LG---_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_05 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RG_1RA0LF_1LF0RF_0LD1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LG_1LA0RF_1RF0LF_0RD1RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_06 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_0LE1LB_1RF0LC_0RA0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0RC_0RE1RB_1LF0RC_0LA0LG_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_07 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0RD1RE_0LC0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0LD1LE_0RC0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_08 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LE1LD_1LB1LC_1RF0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0RE1RD_1RB1RC_1LF0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD1LD_1LE1RF_1RA1LA_0RG0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD1RD_1RE1LF_1LA1RA_0LG0RB_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_10 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD0LB_1RA0LC_0RB0LC_1RG---_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD0RB_1LA0RC_0LB0RC_1LG---_0LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG1LD_1LA0LE_1RB0LF_1LG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG1RD_1RA0RE_1LB0RF_1RG---_0RC1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3667_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RG1RD_1RE1LD_1RC0LF_---0LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LG1LD_1LE1RD_1LC0RF_---0RD_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RF0LD_0RE0LC_1LC---_1RA1RB_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LF0RD_0LE0RC_1RC---_1LA1LB_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_---0LD_1LE0LF_1RA0RG_1LG1LC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---0RD_1RE0RF_1LA0LG_1RG1RC_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RD_1RF1RG_1RD0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LD_1LF1LG_1LD0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_16 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RE1RD_0RB1LA_0LF1LE_1RD0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LE1LD_0LB1RA_0RF1RE_1LD0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3667_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LA1LD_1RA0LG_1RD1LF_0LB0RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RA1RD_1LA0RG_1LD1RF_0RB0LF_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_18 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1LC_0RB0LB_---0RF_1RA0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1RC_0LB0RB_---0LF_1LA0LG_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RD1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LD1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC0LD_1RA1LE_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LE0RD_1RC0RD_1LA1RE_1RA1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3667_21 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_0LB0LF_1RA1RE_0RD1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_0RB0RF_1LA1LE_0LD1LF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_22 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_0LA0LC_1LC1RF_1RB1RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_0RA0RC_1RC1LF_1LB1LG_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_23 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LG_1RE1LD_1RF1LE_1LC1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RG_1LE1RD_1LF1RE_1RC1LA_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3667_24 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0RF_0LB0LA_1LD1RG_0RE0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0LF_0RB0RA_1RD1LG_0LE0LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
