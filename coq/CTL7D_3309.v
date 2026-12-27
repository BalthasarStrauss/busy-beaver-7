(* CTL7D_3309.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3309) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_00 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_0RC1RG_0LB1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_0LC1LG_0RB1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_01 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA1RE_0LE0RF_1LD---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA1LE_0RE0LF_1RD---_1RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RD1RA_1LE0LF_0RB1LD_1LC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LD1LA_1RE0RF_0LB1RD_1RC0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_03 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1RD1LC_1LG1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1LD1RC_1RG1RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3309_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0RA0LE_0LF1RD_1LG---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0LA0RE_0RF1LD_1RG---_0RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LC0LE_1LF0RA_---0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_1RC0RE_1RF0LA_---0RG_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA1LD_0RE0LE_1LD0LF_1LC---_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA1RD_0LE0RE_1RD0RF_1RC---_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_1LA1RD_0RC1LE_---0RB_0LG0LA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1RA1LD_0LC1RE_---0LB_0RG0RA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_09 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_0RE0LF_---1LC_1LD0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_0LE0RF_---1RC_1RD0RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD1RA_1LE1LC_0RC0LD_0RG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RD1LA_1RE1RC_0LC0RD_0LG1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_0LE0LG_1RC1RB_1RC---_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_0RE0RG_1LC1LB_1LC---_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_12 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RE0RD_1LE1LD_1RF0LD_---1RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LE0LD_1RE1RD_1LF0RD_---1LB_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_13 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1LD_1RE1LC_0RA1RF_0RG0LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0RD1RD_1LE1RC_0LA1LF_0LG0RC_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_14 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_1LE1RD_1RC1LF_0LD0LE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LG_1RE1LD_1LC1RF_0RD0RE_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_15 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_0RF0RD_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_0LF0LD_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_16 : ~halts (TM_from_str "1RB0RC_1RC0RB_0RD0LE_1RE1LG_1LC1RF_0RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LB_0LD0RE_1LE1RG_1RC1LF_0LG---_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_17 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0LC_1RE0RG_0LB0RB_1LB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_1LD0RC_1LE0LG_0RB0LB_1RB1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_18 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LC1LD_1RB0LE_1LD0LG_1LF0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RC1RD_1LB0RE_1RD0RG_1RF0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_19 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF0LG_1LB0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF0RG_1RB0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_20 : ~halts (TM_from_str "1RB0RD_0LC---_0LF1LD_1RE1LC_1RG1LA_1RE0LE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RF1RD_1LE1RC_1LG1RA_1LE0RE_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_21 : ~halts (TM_from_str "1RB0RD_0LC0RE_1RA1LD_0LE0LF_1RA1LB_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_1LA1RD_0RE0RF_1LA1RB_1RE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_22 : ~halts (TM_from_str "1RB0RD_0LC1LC_0LD1LC_1RE0LE_1RF1LG_1LB0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_0RD1RC_1LE0RE_1LF1RG_1RB0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_23 : ~halts (TM_from_str "1RB0RD_0LC1LC_0LD1LC_1RE0LE_1RF1LG_1RB0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_0RD1RC_1LE0RE_1LF1RG_1LB0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3309_24 : ~halts (TM_from_str "1RB0RD_0LC1RB_1LD1LC_1RE0LB_1LB0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_1RD1RC_1LE0RB_1RB0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
