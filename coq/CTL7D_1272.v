(* CTL7D_1272.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1272) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0RB0LB_0RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0LB0RB_0LG1LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1272_02 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_0LE0LE_1LF1LD_1RG1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_---0RD_0RE0RE_1RF1RD_1LG1LC_0LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LD_1LE1LC_1RA0LD_0LB1RG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD1RD_1RE1RC_1LA0RD_0RB1LG_1LE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_05 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0RD_1LE0LD_1RA0LF_1RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD0LD_1RE0RD_1LA0RF_1LE1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_06 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_0LE1LD_1RE1RA_1RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LE_0RE1RD_1LE1LA_1LG1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LF_1RE1RF_1LB0LB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RF_1LE1LF_1RB0RB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LE_---0LC_1LF0LG_0LG0LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RE_---0RC_1RF0RG_0RG0RE_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1272_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LD_1RB1LD_1RA0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LA_0RE1RD_1LB1RD_1LA0RA_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_10 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD1LD_1LE1LB_1RA0LC_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_0RD1RD_1RE1RB_1LA0RC_0LG0RF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_11 : ~halts (TM_from_str "1RB0RF_1RC1LG_1RD0LC_1LE0RE_1RA1LC_---0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1LD0RC_1RE0LE_1LA1RC_---0LG_1LC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_12 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD0RE_0LE1LD_1RA0LF_0RG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD0LE_0RE1RD_1LA0RF_0LG0RE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_13 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_1LE0LD_0LF1LE_0RG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_1RE0RD_0RF1RE_0LG1RB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1272_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD---_---1LE_1LA1LF_1RA0LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD---_---1RE_1RA1RF_1LA0RE_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_15 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RF_1LE0LD_1LF0LE_1RA1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LF_1RE0RD_1RF0RE_1LA1RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_16 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1LD_0LE1LF_0RF0LE_0LG0LC_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LA1RD_0RE1RF_0LF0RE_0RG0RC_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_17 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LC_1LE1LD_0RF0LE_0RC1RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1RC_1RE1RD_0LF0RE_0LC1LA_1LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_18 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LA_1RE0RA_0LF---_1LG1LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RA_1LE0LA_0RF---_1RG1RF_1RB0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_19 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_20 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RD_1LE1RB_0LF1LF_1LA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LD_1RE1LB_0RF1RF_1RA0LG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_21 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE0RF_1RA1LF_1LE0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE0LF_1LA1RF_1RE0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_22 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LG1LD_1RE0LC_---1RF_1RB1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RG1RD_1LE0RC_---1LF_1LB1LG_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LE0LD_1LE1LC_1RB1LF_0LA---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RE0RD_1RE1RC_1LB1RF_0RA---_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1272_24 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LF_0RC0LF_1RD0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RF0RD_1LA0RF_0LC0RF_1LD0RD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
