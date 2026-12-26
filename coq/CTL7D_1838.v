(* CTL7D_1838.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1838) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_1RE1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_1LE1RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_01 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1LC_1RA0LE_1LG0LF_---1LD_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1RC_1LA0RE_1RG0RF_---1RD_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_0LA1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_0RA1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_03 : ~halts (TM_from_str "1RB1RD_1RC0RB_0RD0RG_0LE1LG_1LF1LB_---0LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_0LD0LG_0RE1RG_1RF1RB_---0RD_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_04 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0LE_0RA1RE_1RD1LF_0LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD0RE_0LA1LE_1LD1RF_0RG0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1838_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RF_0LE1LE_1LF1LD_1LA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA0LF_0RE1RE_1RF1RD_1RA0LE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RF_1LC1LE_1RG1LF_---0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0LF_1RC1RE_1LG1RF_---0RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RE_0RF1LE_1LC0LE_---0LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LE_0LF1RE_1RC0RE_---0RG_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_08 : ~halts (TM_from_str "1RB1RE_0LC---_0LE0LD_1LC0RG_1RF0LG_1RA0RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0RE0RD_1RC0LG_1LF0RG_1LA0LC_1RD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_09 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1RA0LC_1LC0RF_1RG0RC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_1LA0RC_1RC0LF_1LG0LC_0LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_10 : ~halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1LA0RF_1RB1LF_1LG0LD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_---1RD_1RA0LF_1LB1RF_1RG0RD_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_11 : ~halts (TM_from_str "1RB1RE_0LC0RG_0LA0LD_1RC0LF_1RA0RD_1RG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0RA0RD_1LC0RF_1LA0LD_1LG1RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_12 : ~halts (TM_from_str "1RB1RE_0LC1LA_1LD1LB_1RA0RG_1RF1RD_---0RD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RA_1RD1RB_1LA0LG_1LF1LD_---0LD_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LC1LG_1RA0LF_1LB1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE1RD_1RC1RG_1LA0RF_1RB1RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_14 : ~halts (TM_from_str "1RB1RE_0LC1RD_0LD1LC_0RA1RB_0LE1LF_1LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_0RD1RC_0LA1LB_0RE1RF_1RG0RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_15 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0RF_1RE1LF_1LF0LE_1RG1LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0LD0LF_1LE1RF_1RF0RE_1LG1RD_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_16 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LD_1RA0RF_0RA1RC_1LG0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_0RD1RD_1LA0LF_0LA1LC_1RG0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_17 : ~halts (TM_from_str "1RB1RE_1LC---_0LC1LD_1RA0LG_1LE0RF_0LF1RA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RC1RD_1LA0RG_1RE0LF_0RF1LA_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_18 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1LD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1RD1LA_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_19 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD0LB_0RA0LE_1RG0RF_1RG---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD0RB_0LA0RE_1LG0LF_1LG---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_20 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1LC1RE_0RA0RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_1RC1LE_0LA0LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_21 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RD1LB_1RA0LA_1RF0RA_0RD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LD1RB_1LA0RA_1LF0LA_0LD1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_22 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RE0LD_1LC1LG_0RA1RA_1LB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LE0RD_1RC1RG_0LA1LA_1RB1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_0RF0LB_1LC1LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_0LF0RB_1RC1RG_1RF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1838_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_0RG0LF_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_0LG0RF_1RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
