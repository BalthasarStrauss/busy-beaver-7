(* CTL7D_2746.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2746) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_00 : ~halts (TM_from_str "1RB0RB_0RC0LB_1RD1LC_1RE1LF_1LC1LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1LD1RC_1LE1RF_1RC1RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_01 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1RA_1LE0RG_0LF1LB_1LA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1LA_1RE0LG_0RF1RB_1RA0RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_02 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LE_1RE1RA_1LC0LF_1LE0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0RE_1LE1LA_1RC0RF_1RE0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_03 : ~halts (TM_from_str "1RB0RB_1LC---_0LA0LD_1RE0LE_0RF1LG_0LG1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0RA0RD_1LE0RE_0LF1RG_0RG1LE_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_04 : ~halts (TM_from_str "1RB0RB_1LC0LB_0RE1LD_1LB---_0RA0RF_1RE0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_0LE1RD_1RB---_0LA0LF_1LE0RG_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_05 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1LA_0LF1RE_0RD1LC_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1RA_0RF1LE_0LD1RC_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_06 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RE1LD_1RA1LG_1LF0RD_---1LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LE1RD_1LA1RG_1RF0LD_---1RG_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_07 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA0LD_1RE0LE_0RB1LG_0RD---_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA0RD_1LE0RE_0LB1RG_0LD---_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_08 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LD0LB_1LE0LG_1RF1RB_0LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RD0RB_1RE0RG_1LF1LB_0RA0LE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2746_09 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LD1LC_1RE0LC_---0RF_1RA0RD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1RD1RC_1LE0RC_---0LF_1LA0LD_0LA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_10 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA0LD_1RE0LE_1RF1LG_0LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA0RD_1LE0RE_1LF1RG_0RA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_11 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_---0RA_0LA1LG_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_---0LA_0RA1RG_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_12 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1RE0LC_0RG0RA_0LA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1LE0RC_0LG0LA_0RA1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_13 : ~halts (TM_from_str "1RB0RB_1LC0RE_---1LD_1RA0LD_1RF1LA_0RG1RD_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_---1RD_1LA0RD_1LF1RA_0LG1LD_1LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2746_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LG0LD_0RE0LE_1LF1LB_1RA1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RG0RD_0LE0RE_1RF1RB_1LA1LC_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_15 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0LC_1RD0RE_0LF1RF_1LG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0RC_1LD0LE_0RF1LF_1RG---_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_16 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1RG0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1LG0RD_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_17 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD0LC_0LE1LA_1RF1RA_1RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD0RC_0RE1RA_1LF1LA_1LE0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RB1LC_0RB1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LB1RC_0LB1RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RA_0LE0LB_1RA0LG_0RA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD1LA_0RE0RB_1LA0RG_0LA0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2746_20 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC0LB_0RF0RC_1RA0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LE0RD_1RC0RB_0LF0LC_1LA0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_21 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RF_1LE1RA_1LF0LF_0LG0LE_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LF_1RE1LA_1RF0RF_0RG0RE_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_22 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD1RD_1LE0LA_---1LF_1LG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD1LD_1RE0RA_---1RF_1RG1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_23 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0LG_---1LE_0LA0LF_1LA1LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0RG_---1RE_0RA0RF_1RA1RE_0LA1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2746_24 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE0LA_1LF---_1LG0LD_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD0RF_0LE0RA_1RF---_1RG0RD_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
