(* CTL7D_1172.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1172) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1172_00 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_0RB0LA_1LB1LG_0LC0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_0LB0RA_1RB1RG_0RC0LD_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1172_01 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_1RG0LA_1LB1LC_0LC0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_1LG0RA_1RB1RC_0RC0LD_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_02 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RG_1RF0LA_1RF0LB_---0RB_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LG_1LF0RA_1LF0RB_---0LB_1RA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RD_0RE0LA_0LF0LB_1RG1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_0RD0LD_0LE0RA_0RF0RB_1LG1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_1RA1LE_1LA0LF_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_1LA1RE_1RA0RF_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RE_1RG0LA_1LF0RD_0LC1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LE_1LG0RA_1RF0LD_0RC1RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RF_0RE0LA_1LA0LG_0LA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LF_0LE0RA_1RA0RG_0RA1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LA_0RE1RG_1LF0LC_0LB---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RA_0LE1LG_1RF0RC_0RB---_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LC_1RE1RG_1RF1LF_0LB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RC_1LE1LG_1LF1RF_0RB0LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1172_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RB_1RE1RC_0LA0LF_0RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LB_1LE1LC_0RA0RF_0LG1RF_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RB_1RE1RD_1LF0RG_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LB_1LE1LD_1RF0LG_---1RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_11 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RA_1RE0LG_1LB0LF_1LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD1LA_1LE0RG_1RB0RF_1RG0RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_12 : ~halts (TM_from_str "1RB1LE_1RC1LC_1RD0LG_0LA1RC_---0LF_0RC0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1LD0RG_0RA1LC_---0RF_0LC0RB_1RB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_13 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD0LG_1LE1RF_1LA0LE_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD0RG_1RE1LF_1RA0RE_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_14 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD1RG_1LE0LB_0LF---_1LB0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD1LG_1RE0RB_0RF---_1RB0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1172_15 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD1RG_1RE0LF_0RF1RD_1LA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD1LG_1LE0RF_0LF1LD_1RA0RA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_16 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB---_1LE0LB_0RF0LD_1RE1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RB---_1RE0RB_0LF0RD_1LE1LG_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_17 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1172_18 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0LA_1LB0RC_0LG0LF_0RC1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1LD0RA_1RB0LC_0RG0RF_0LC1RF_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_19 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RD_0LA1RF_1LB0LA_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1LD0LD_0RA1LF_1RB0RA_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_20 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD1RF_1LB0LD_1LA0LB_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1LD1LF_1RB0RD_1RA0RB_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_21 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD1RF_1RE---_1RF0LG_1LA0RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1LD1LF_1LE---_1LF0RG_1RA0LB_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_22 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD1RC_1LE1LG_1LA0LD_---0RC_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD1LC_1RE1RG_1RA0RD_---0LC_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1172_23 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0LA_---1LC_1LF0LF_1RG0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0RA_---1RC_1RF0RF_1LG0RE_0LB0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1172_24 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RE_0RB1RA_1LC0LE_0RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LE_0LB1LA_1RC0RE_0LG---_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
