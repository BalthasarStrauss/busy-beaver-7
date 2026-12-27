(* CTL7D_3941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_00 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LD0LG_1RF1RE_1LF---_1RG0LA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0RD0RG_1LF1LE_1RF---_1LG0RA_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_01 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD---_1LF1RE_0RD0RA_1LG0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0RD---_1RF1LE_0LD0LA_1RG0RG_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_02 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LE_0RB0LA_---1LF_1LF1LC_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0RE_0LB0RA_---1RF_1RF1RC_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_03 : ~halts (TM_from_str "1RB0LC_0LC0LB_1RE1LD_1LA1LA_0RF0LA_0RG---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_1LE1RD_1RA1RA_0LF0RA_0LG---_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_04 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RA1LD_0LE1LE_1LA1LF_1LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1LA1RD_0RE1RE_1RA1RF_1RG1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_05 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LE1LD_1LC0RA_1LA1RF_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RE1RD_1RC0LA_1RA1LF_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_06 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RE1LA_1RC0LB_1LC0RF_1RE0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LE1RA_1LC0RB_1RC0LF_1LE0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_07 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD0RB_0LE---_1LF0RC_1LA0RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD0LB_0RE---_1RF0LC_1RA0LA_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3941_08 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LF1LD_1RE0LA_0LB0RF_1RE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RF1RD_1LE0RA_0RB0LF_1LE1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_09 : ~halts (TM_from_str "1RB0LC_0LC1LF_1LA1LD_0LE1LC_1RA0LB_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RF_1RA1RD_0RE1RC_1LA0RB_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_10 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_0LE1LD_1RF1RE_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RF_0RE1RD_1LF1LE_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_11 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RG_1LE1LD_0LA1LF_1LC---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LG_1RE1RD_0RA1RF_1RC---_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RF_1LD1LE_1LB---_1RG0RF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_0LD1LF_1RD1RE_1RB---_1LG0LF_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3941_13 : ~halts (TM_from_str "1RB0LC_0RC0RC_0RD0LB_1LE1RC_0LF---_0LA0LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LC_0LD0RB_1RE1LC_0RF---_0RA0RG_1RG1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3941_14 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LA---_1RF0LG_0RG0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD1RE_1RA---_1LF0RG_0LG0LE_1LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_15 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_0LG0LG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_0RG0RG_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_16 : ~halts (TM_from_str "1RB0LC_1LA0LD_1RD1RF_0LE0RC_1RE1LB_0RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1LD1LF_0RE0LC_1LE1RB_0LG---_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_17 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB0LE_---1RE_1RF1LA_1LG0RA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB0RE_---1LE_1LF1RA_1RG0LA_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_18 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LA_1RE---_1RF1RG_1RG1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RA_1LE---_1LF1LG_1LG1RF_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_19 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LF_0LB1RC_0RD1LF_1RG1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RF_0RB1LC_0LD1RF_1LG1RB_---0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_20 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LC_1LE1RA_0LG0LF_---0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB1RC_1RE1LA_0RG0RF_---0RE_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LC_1LB1LD_1RB1RF_0RG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RC_1RB1RD_1LB1LF_0LG0RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RD_0LE1RF_0RG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LD_0RE1LF_0LG---_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_23 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LA_1RE1RF_0RA1RD_0RC0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1RA_1LE1LF_0LA1LD_0LC0RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3941_24 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_---1RE_1RF0RG_0RB0RB_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_---1LE_1LF0LG_0LB0LB_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
