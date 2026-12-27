(* CTL7D_5941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0LA_1RE1RD_1LC1RC_1LD0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0RA_1LE1LD_1RC1LC_1RD0RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD0RE_1RE---_1LA0RG_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD0LE_1LE---_1RA0LG_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_02 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0RC_1RE0LA_1LG1RC_0LD0LF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RD0LC_1LE0RA_1RG1LC_0RD0RF_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_03 : ~halts (TM_from_str "1RB1LF_1LC0LC_0LD1LC_0RE1RG_0RF1RG_---1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_0RD1RC_0LE1LG_0LF1LG_---1LE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA1LD_0RB1RE_0LA0LE_0RG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA1RD_0LB1LE_0RA0RE_0LG0RF_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5941_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA1LD_0RE0LC_1LA0LC_1LE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA1RD_0LE0RC_1RA0RC_1RE1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5941_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE1LD_0LB0LD_1RA0LG_1RA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE1RD_0RB0RD_1LA0RG_1LA1LF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_07 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0RD_0RE1RD_1LA1RE_---1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0LD_0LE1LD_1RA1LE_---1RG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_08 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LA0RD_0RB1RE_1RD0LG_---1LB_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0RA0LD_0LB1LE_1LD0RG_---1RB_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LA1LC_1RF1RA_0LG0RA_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_1RA1RC_1LF1LA_0RG0LA_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_10 : ~halts (TM_from_str "1RB1LF_1RC---_1LC1LD_0LE0LD_0RF1RC_0RG1RF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RC1RD_0RE0RD_0LF1LC_0LG1LF_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC0LD_1LA0RE_0RC---_0LG1LB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RC0RD_1RA0LE_0LC---_0RG1RB_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_12 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LB1LE_1LA0LD_0RC1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RB1RE_1RA0RD_0LC1RG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0LE_1LF1LB_0RA0LE_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0RE_1RF1RB_0LA0RE_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD---_1LE1RD_1LG1LA_0RB0LE_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD---_1RE1LD_1RG1RA_0LB0RE_0RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_15 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1RF_1LE1RC_---0LA_1RC0LE_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1LF_1RE1LC_---0RA_1LC0RE_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_16 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RF_0LE---_1RA1LF_0LA1LB_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LF_0RE---_1LA1RF_0RA1RB_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_17 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LB---_1LB0LG_1LE1RC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LF_1RB---_1RB0RG_1RE1LC_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_18 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD0RD_0RE1LA_1LE0LF_1LD---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD0LD_0LE1RA_1RE0RF_1RD---_0RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_19 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD1RC_1RE1RD_1LB1LA_1LE0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD1LC_1LE1LD_1RB1RA_1RE0RB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA1LD_0RB1LF_1RA0LE_1RA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LA1RD_0LB1RF_1LA0RE_1LA0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_21 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RG1LD_1RE---_0RC1RF_0LG0RE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1LG1RD_1LE---_0LC1LF_0RG0LE_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RB1LD_1LE1LA_0RF1RC_0LB0RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0LB1RD_1RE1RA_0LF1LC_0RB0LF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_23 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0LE0LA_1RF1RB_0RE0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1RD_0RE0RA_1LF1LB_0LE0LF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5941_24 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LF0LD_0RD1RE_0RB0LA_1RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RF0RD_0LD1LE_0LB0RA_1LG0RE_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
