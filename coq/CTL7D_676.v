(* CTL7D_676.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 676) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_00 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RF_1LE0LC_1RA0LD_0RG---_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD1LF_1RE0RC_1LA0RD_0LG---_1LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_01 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LD_0RE1LG_1LF1RD_0LA---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD0RD_0LE1RG_1RF1LD_0RA---_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_02 : ~halts (TM_from_str "1RB0RE_1LB0RC_1RD1LD_0LE1RG_1RA0LF_1LE0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_1LD1RD_0RE1LG_1LA0RF_1RE0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_03 : ~halts (TM_from_str "1RB0RE_1LC---_1LE1LD_1RD0RA_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE1RD_1LD0LA_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LG0LD_0LE---_1RF0LC_0RA0RF_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RG0RD_0RE---_1LF0RC_0LA0LF_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_676_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LG0LD_1LA0LE_1LC0LF_0RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RG0RD_1RA0RE_1RC0RF_0LA---_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE1LD_0LC1LF_1RA0LD_1LG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE1RD_0RC1RF_1LA0RD_1RG---_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_07 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LA0LD_1RA0LC_1RA1RF_1RG---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RA0RD_1LA0RC_1LA1LF_1LG---_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_08 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LF1LD_1RA1LG_1RA0LF_1LE1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1RF1RD_1LA1RG_1LA0RF_1RE1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LA1LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA0LF_1RA0RC_1LD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1RA0RF_1LA0LC_1RD1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_676_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LC0LD_1LE0LB_1RA1LA_0RG0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RC0RD_1RE0RB_1LA1RA_0LG0LC_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LB_0RE1RC_1RA1RF_1RD0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RB_0LE1LC_1LA1LF_1LD0RF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LD_0RE0LC_0LF---_1RA1RB_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD0RD_0LE0RC_0RF---_1LA1LB_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LA0LD_1LE0LF_1RA1LE_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RA0RD_1RE0RF_1LA1RE_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1LA_0RE1RG_1LC1RF_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD1RA_0LE1LG_1RC1LF_1LD0LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_676_16 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1LC1RF_0RA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1RC1LF_0LA0RD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_17 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LD0LB_0RA1RG_1RF1RD_1RC1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1RD0RB_0LA1LG_1LF1LD_1LC1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_18 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_0LE0LD_1LC1RA_0LG1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_0RE0RD_1RC1LA_0RG1RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_19 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RE1LD_1LB0LG_1RB0RF_0LE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LE1RD_1RB0RG_1LB0LF_0RE1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_0LG---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_0RG---_0LA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LG1LD_1LA0LF_1LF1RB_1LD1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RG1RD_1RA0RF_1RF1LB_1RD1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_1LC0LC_1RF1RB_---1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB1RD_1RC0RC_1LF1LB_---1LG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LF1LD_1LE0LC_1RA0LD_---0LG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RF1RD_1RE0RC_1LA0RD_---0RG_0LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_676_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LF1LD_1LE0LC_1RA0LD_---1LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RF1RD_1RE0RC_1LA0RD_---1RG_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
