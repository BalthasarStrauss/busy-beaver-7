(* CTL7D_3507.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3507) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_00 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RF1LD_1RC1LE_0LD0LE_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LF1RD_1LC1RE_0RD0RE_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RD0LB_1RA0RC_1LF0RD_0LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LD0RB_1LA0LC_1RF0LD_0RG0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3507_02 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1RE0LA_1RA1RD_1RB0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0RD1RB_1LE0RA_1LA1LD_1LB0RG_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA0LG_1LC1RB_0LA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA0RG_1RC1LB_0RA0RB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3507_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA1LD_1LA1LF_1RC0LE_---0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA1RD_1RA1RF_1LC0RE_---0RG_0LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3507_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LC0LD_1LE0LB_1RA1LA_0RG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RC0RD_1RE0RB_1LA1RA_0LG0LC_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LC1LD_1LE0LF_1RA0LD_1RC0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RC1RD_1RE0RF_1LA0RD_1LC0LF_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RD1LB_1RF1RG_0LG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LD1RB_1LF1LG_0RG---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LG1LD_0RE1LF_1RA0LE_1LD0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RG1RD_0LE1RF_1LA0RE_1RD0RC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LA1RF_---0LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RA1LF_---0RG_0LC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC1LF_1LE1RA_1LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC1RF_1RE1LA_1RG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LF1LD_0RE---_1RG0LC_0LE1LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RF1RD_0LE---_1LG0RC_0RE1RB_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_12 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RF_1LE0LG_0RC0RF_1LG0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LF_1RE0RG_0LC0LF_1RG0RD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_13 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1LE0LC_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_1RE0RC_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1LF1LA_1RG1RD_0LE0LC_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1RF1RA_1LG1LD_0RE0RC_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3507_15 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RE_1LA0LD_1RF0LB_1LC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LE_1RA0RD_1LF0RB_1RC1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_16 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LC_1LF1LA_1RD1RA_1RE1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RC_1RF1RA_1LD1LA_1LE1RC_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_17 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1RF_1RC1LE_1LD0LB_0RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1LF_1LC1RE_1RD0RB_0LA0LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_18 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0RG_1LE---_1RA0LF_1LE0LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD0LG_1RE---_1LA0RF_1RE0RG_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_19 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0LD_1RA1LC_0RG1RF_0RD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0RD_1LA1RC_0LG1LF_0LD1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_20 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RE1RD_1LB0RA_0RD0LB_0RG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_1LE1LD_1RB0LA_0LD0RB_0LG1LA_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_21 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LG0RD_1RE---_1LB1RA_0RC0LE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_0RG0LD_1LE---_1RB1LA_0LC0RE_1RF0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3507_22 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1LC_1RE1LF_1RA0LE_1RE1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_0RD1RC_1LE1RF_1LA0RE_1LE1RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_23 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1LD_1LA0RG_1RF0LD_---1RC_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LE1RD_1RA0LG_1LF0RD_---1LC_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3507_24 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LC_1RG1LE_---0LF_0RB0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RC_1LG1RE_---0RF_0LB0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
