(* CTL7D_3679.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3679) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_00 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RE1LD_1LC0LA_0RA1RE_1LG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_0LE1RD_1RC0RA_0LA1LE_1RG0LD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3679_01 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RA1RD_1LD1LE_1LB0LD_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_1LA1LD_1RD1RE_1RB0RD_---0LG_1LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_02 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1LE1RG_0LF0LG_0LA0RE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1RE1LG_0RF0RG_0RA0LE_0LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RD_0LE1RG_0LA0LE_1LE0LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LD_0RE1LG_0RA0RE_1RE0RF_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0LG_0LE0RF_1RF1LE_1RC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0RG_0RE0LF_1LF1RE_1LC1RA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RD_1RE0RD_1LB0LA_1LF1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LD_1LE0LD_1RB0RA_1RF1RE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LA_1LE1RB_1LA1LE_0LC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RA_1RE1LB_1RA1RE_0RC1RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_07 : ~halts (TM_from_str "1RB1LF_0RC1LC_1RD0LD_1RE1LG_1LA0LF_0RB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RC_1LD0RD_1LE1RG_1RA0RF_0LB0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0RA_1LB0RA_0LB0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0LA_1RB0LA_0RB0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_09 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD1LA_1RE1LD_1LF0RF_0RG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_0LD1RA_1LE1RD_1RF0LF_0LG0RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_10 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD1LG_1LD0LE_0RA1LA_1LF0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD1RG_1RD0RE_0LA1RA_1RF0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_11 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LD_1RE0LG_1LA0LF_0LC0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1LD0RD_1LE0RG_1RA0RF_0RC0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LE0RE_1RB1LG_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RE0LE_1LB1RG_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA1RE_0LE0RC_0LA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA1LE_0RE0LC_0RA0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE0RB_1RC1LA_1LA0LC_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE0LB_1LC1RA_1RA0RC_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_1LE0LG_1RF0LD_0RB0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RB_1RE0RG_1LF0RD_0LB0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_16 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE1LD_0LC1LE_1RA1RB_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE1RD_0RC1RE_1LA1LB_---1RG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_17 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RC0LD_1LA---_0RF1LF_0LG0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LC0RD_1RA---_0LF1RF_0RG0LB_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LE1LD_0LC1LF_0RD1RG_1LA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RE1RD_0RC1RF_0LD1LG_1RA---_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG0LD_1LA1LC_0RA1RB_1RE0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RG0RD_1RA1RC_0LA1LB_1LE0RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_20 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LD1LC_0RE---_1LF0RA_1LA0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0RD1RC_0LE---_1RF0LA_1RA0RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3679_21 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD1RC_0LE0LC_1LA0LC_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RD1LC_0RE0RC_1RA0RC_1LG0LB_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_22 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3679_23 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RD0LB_1RG1RE_0RA0RF_1LB1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_0LD0RB_1LG1LE_0LA0LF_1RB1LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3679_24 : ~halts (TM_from_str "1RB1LF_1LC1RG_---0LD_1LE0LA_1LF0LC_0RG0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_---0RD_1RE0RA_1RF0RC_0LG0LG_1LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
