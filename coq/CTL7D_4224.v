(* CTL7D_4224.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4224) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LA_0LE0LA_1LA1RE_1LE---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RA_0RE0RA_1RA1LE_1RE---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4224_01 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1LE0LA_0LA0LD_1RG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1LA_1RE0RA_0RA0RD_1LG---_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_02 : ~halts (TM_from_str "1RB1LG_0RC1LB_1RD0LA_1LE0RF_1LA1LD_0RC0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RB_1LD0RA_1RE0LF_1RA1RD_0LC0RD_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_03 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RG_---0LE_0LG1LF_1LG1LB_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0LG_---0RE_0RG1RF_1RG1RB_0RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_04 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RA_1LE0LD_0RF1LD_---0LA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD0LA_1RE0RD_0LF1RD_---0RA_1LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_05 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LE0RD_1RA1LB_1LF1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1RE0LD_1LA1RB_1RF1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_---0LD_1RE0LE_1RF1LC_1LA0LB_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---0RD_1LE0RE_1LF1RC_1RA0RB_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LG1RD_---1RE_1LB1RF_0RD1LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RG1LD_---1LE_1RB1LF_0LD1RC_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_08 : ~halts (TM_from_str "1RB1LG_1LC1LB_0LD0LC_1RD0RE_1LA0RF_1RE1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0RD0RC_1LD0LE_1RA0LF_1LE1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LA0LD_0LE---_0LF0RA_1RG1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1RA0RD_0RE---_0RF0LA_1LG1RD_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA1RD_---1RE_1RF1RD_0RB1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA1LD_---1LE_1LF1LD_0LB1RF_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4224_11 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LD1LC_0RE0LG_0LA0RF_1RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RD1RC_0LE0RG_0RA0LF_1LG1RA_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_12 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RF_1RE0RF_0LF1RA_1RG0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD0LF_1LE0LF_0RF1LA_1LG0LG_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RD_1RA0LE_0LF0LD_1LC1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LD_1LA0RE_0RF0RD_1RC1RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_14 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RF_---0LE_1LA1LF_1RA0LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LF_---0RE_1RA1RF_1LA0RB_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_15 : ~halts (TM_from_str "1RB1LG_1RC0LF_0RD1RD_1RE0LB_1LB1RC_1LA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_0LD1LD_1LE0RB_1RB1LC_1RA1RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_16 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0RG_1LE---_1LG1LF_1LA0LF_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0LG_1RE---_1RG1RF_1RA0RF_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_17 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1LF_1RE---_1LF0LA_1LG1LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1RF_1LE---_1RF0RA_1RG1RC_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4224_18 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0LC_1RE0LC_0RA1RF_1RF0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0RC_1LE0RC_0LA1LF_1LF0LD_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4224_19 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0LG_0RE0RC_1RF0RA_1LE---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1LD0RG_0LE0LC_1LF0LA_1RE---_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_20 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LG_1RE1RB_0LB---_1LA0LB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RG_1LE1LB_0RB---_1RA0RB_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_21 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_1RF0RC_1LE1RD_---1LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LE_1LF0LC_1RE1LD_---1RB_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_22 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD1RA_---1LE_1LA0LF_1RC1RC_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD1LA_---1RE_1RA0RF_1LC1LC_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_23 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0LD_1LE1RE_0RA1LF_0LA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0RD_1RE1LE_0LA1RF_0RA0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4224_24 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1RE_0LF0LE_1RA0RC_1LA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1LE_0RF0RE_1LA0LC_1RA0RD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
