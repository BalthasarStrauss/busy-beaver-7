(* CTL7D_638.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 638) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD0LE_1LA1RF_1LF1LE_0RG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD0RE_1RA1LF_1RF1RE_0LG1RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_0LE0LF_1RA1LD_0LD1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD1LG_0RE0RF_1LA1RD_0RD1RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_1RD1RG_0LE0LF_1RA1LD_0LD1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1LD1LG_0RE0RF_1LA1RD_0RD1RE_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_03 : ~halts (TM_from_str "1RB0RE_0RC0RB_0LD0LF_1LE0LD_1RG0LF_1LD1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_0RD0RF_1RE0RD_1LG0RF_1RD1LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_04 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RA_0LE---_1LG1LF_0LE0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD0LA_0RE---_1RG1RF_0RE0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_638_05 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RD_0LE0LB_1RF0LC_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD0LD_0RE0RB_1LF0RC_0LG---_0RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_638_06 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD0RD_0LE0LB_1RF0LC_0RG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD0LD_0RE0RB_1LF0RC_0LG---_1RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1LF_1LE0LC_1RA0LD_1LG---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD1RF_1RE0RC_1LA0RD_1RG---_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_08 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RE_1LE0LF_1RA0LD_1LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1RD1LE_1RE0RF_1LA0RD_1RG0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_09 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD0RF_1LE0LG_0LF0LD_1LA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD0LF_1RE0RG_0RF0RD_1RA1RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_10 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RA_1LE0RD_1LF0LD_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LA_1RE0LD_1RF0RD_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_11 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA0RF_1LC1RG_1RA0LD_1RC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA0LF_1RC1LG_1LA0RD_1LC0RC_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_638_12 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LC1LD_1LA0RA_0RA0LF_0LG---_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RC1RD_1RA0LA_0LA0RF_0RG---_1LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_13 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_1LE0LF_1RA0LD_1LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD0RC_1RE0RF_1LA0RD_1RG0RD_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_14 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LD1RG_0LE---_1RG0LF_1LE0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1RD1LG_0RE---_1LG0RF_1RE0RE_1LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_638_15 : ~halts (TM_from_str "1RB0RE_0RC0RD_1RD1LC_0LE0LD_1RG1RF_1LD---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1LD1RC_0RE0RD_1LG1LF_1RD---_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_16 : ~halts (TM_from_str "1RB0RE_0RC0RD_1RD1LC_1LE0LF_1RA0LD_0LG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1LD1RC_1RE0RF_1LA0RD_0RG1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_17 : ~halts (TM_from_str "1RB0RE_0RC0RE_0LD0LA_1LA0RA_0RA0LF_1LG---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_0RD0RA_1RA0LA_0LA0RF_1RG---_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_18 : ~halts (TM_from_str "1RB0RE_0RC0RE_0LD1LF_1LE0RC_1RA0LC_1LG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_0RD1RF_1RE0LC_1LA0RC_1RG1LD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_19 : ~halts (TM_from_str "1RB0RE_0RC0RE_0LD1LF_1LE1LE_1RA0LC_1LG1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_0RD1RF_1RE1RE_1LA0RC_1RG1RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_20 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_0LG0LC_0RG1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_0RG0RC_0LG1LA_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_21 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_1RA0LC_0RG1RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_1LA0RC_0LG1LA_1RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_22 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_1RA0LC_0RG1RA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_1LA0RC_0LG1LA_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_638_23 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0LB_1RA0LC_1RG1RA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0RB_1LA0RC_1LG1LA_1RE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_638_24 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD---_1LA0RG_1RA0LC_0RG1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD---_1RA0LG_1LA0RC_0LG1LA_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
