(* CTL7D_1896.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1896) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD0LB_1RG0RE_0RF---_0LC0RD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LD0RB_1LG0LE_0LF---_0RC0LD_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1RA_1LE0RC_1RF0LF_1RG0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA1LA_1RE0LC_1LF0RF_1LG0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_02 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RG_0RE1LC_0LA0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LG_0LE1RC_0RA0RC_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_03 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD0RB_0LE0RA_1LG0RF_1RE---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD0LB_0RE0LA_1RG0LF_1LE---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_0LF0LE_1LD1LE_1LA0RA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD---_0RF0RE_1RD1RE_1RA0LA_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1896_05 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD0RE_1LE1RD_1LB0RG_0LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0LD0LE_1RE1LD_1RB0LG_0RB0RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_06 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD---_0RG1LE_1LA0LE_0RE0RD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD---_0LG1RE_1RA0RE_0LE0LD_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_07 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1RA_1LF0RD_1RA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1LA_1RF0LD_1LA0RG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_08 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RA1LD_1LC0LA_1LC0RF_0LC1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1LA1RD_1RC0RA_1RC0LF_0RC1LG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_09 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG0LC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1896_10 : ~halts (TM_from_str "1RB1RE_0LC1RG_0LF0RD_0RE1RD_1LC0RA_1RF0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_0RF0LD_0LE1LD_1RC0LA_1LF0RB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_11 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1RF_1LE0RF_0LE0LA_1RD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD1LF_1RE0LF_0RE0RA_1LD0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1896_12 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1RG_1LA1LE_---0LF_0LD1LF_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_0RD1LG_1RA1RE_---0RF_0RD1RF_1LC0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_13 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1LA0LC_0LB0RF_---0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LG_1RA0RC_0RB0LF_---0RC_1RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_14 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_15 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_16 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA0LD_1LB1LF_1RD0RB_1LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_0LA0RD_1RB1RF_1LD0LB_1RG0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_17 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RG1RD_0LE1RE_1LB1RC_1LE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LG1LD_0RE1LE_1RB1LC_1RE1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA1LD_0LE0RG_1RC0LB_0LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA1RD_0RE0LG_1LC0RB_0RG0LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LE_1RF---_0RC0LB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RE_1LF---_0LC0RB_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_20 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1LB1RE_1LE0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1RB1LE_1RE0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_21 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_1RE---_0LF1RF_0RB1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_1LE---_0RF1LF_0LB1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_22 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA0LC_---1LB_1RC0RF_1RG1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LA0RC_---1RB_1LC0LF_1LG1LF_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_23 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LB_0RA0LC_0LF0RD_1RD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RB_0LA0RC_0RF0LD_1LD1RG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1896_24 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LE0LG_1RB0LC_0RA---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RE0RG_1LB0RC_0LA---_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
