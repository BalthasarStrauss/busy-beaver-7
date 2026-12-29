(* CTL7D_6446.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6446) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LA1LD_1LE1LC_0RB0LD_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RA1RD_1RE1RC_0LB0RD_1LA0LG_---1LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LD1RA_0RG0RF_0RE0RA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RD1LA_0LG0LF_0LE0LA_0LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_02 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD0RB_0RA0LE_1LG1LF_0LC---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RD0LB_0LA0RE_1RG1RF_0RC---_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_03 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RG_---0LA_0RF1LD_1LB1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LG_---0RA_0LF1RD_1RB1LF_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6446_04 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LE1LF_0RA1LB_1RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RE1RF_0LA1RB_1LG1LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_05 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_06 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD1LG_1LE---_1RA1LB_0RE0RF_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD1RG_1RE---_1LA1RB_0LE0LF_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6446_07 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_0RF1LE_1LF0LF_1LB0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LA_0LF1RE_1RF0RF_1RB0RD_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_08 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD1RB_1LE0LD_1LA0LF_---1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD1LB_1RE0RD_1RA0RF_---1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_09 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD1RA_1LE1LD_0RA0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD1LA_1RE1RD_0LA0RE_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_10 : ~halts (TM_from_str "1RB0RG_0RC1RD_0RD1LF_1LE0LA_0LE0RA_1LF1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0LD1RF_1RE0RA_0RE0LA_1RF1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_0RD0LF_1LE---_0LE1RA_0RG1LA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0LD0RF_1RE---_0RE1LA_0LG1RA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD1RD_1RE1RC_1LF1LE_0RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD1LD_1LE1LC_1RF1RE_0LA0RF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD1RD_1RE1RC_1LF1LE_0RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD1LD_1LE1LC_1RF1RE_0LA0RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_14 : ~halts (TM_from_str "1RB1LA_0LC0RE_0RG1LD_0LE0LB_1LF1RA_1LC---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_0LG1RD_0RE0RB_1RF1LA_1RC---_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_15 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RE_0RA0LF_1LF1RC_1LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LE_0LA0RF_1RF1LC_1RG0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_16 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LF0LD_0RE1LA_1RC---_1RA1LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LG_1RF0RD_0LE1RA_1LC---_1LA1RE_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_17 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_0LE0LB_---1LF_0LA0RD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_0RE0RB_---1RF_0RA0LD_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_18 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA1LF_1RB1RF_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA1RF_1LB1LF_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_19 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RE_1RA0LF_1RC0RF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1RD0LE_1LA0RF_1LC0LF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_20 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RC0LD_---0LE_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LC0RD_---0RE_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_21 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RF0LF_0RB0LE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_1RE1LB_0LF0RF_0LB0RE_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_22 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_1RA0LE_1LA1LF_1RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LB_1LA0RE_1RA1RF_1LC1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_23 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_0RB0LE_1LA1LF_0LC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_0LB0RE_1RA1RF_0RC1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6446_24 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1RA0LE_1LA1LF_0LC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_1LA0RE_1RA1RF_0RC1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
