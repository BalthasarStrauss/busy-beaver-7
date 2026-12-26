(* CTL7D_2239.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2239) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_00 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_0RE1RD_1LF0LG_1LG0LF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LA_0LE1LD_1RF0RG_1RG0RF_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RC_1LE1RD_0LA1LF_1LE1LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LC_1RE1LD_0RA1RF_1RE1RG_0RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_02 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD1RA_0LE0RB_---1LF_1LG0LF_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD1LA_0RE0LB_---1RF_1RG0RF_0RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_03 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA1RC_1LE1RD_0LA1LF_1LB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA1LC_1RE1LD_0RA1RF_1RB1RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_04 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA0RE_1LE---_1LF1RA_0LG0LB_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA0LE_1RE---_1RF1LA_0RG0RB_1LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RG_1LE1RD_0LG1LF_---1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LG_1RE1LD_0RG1RF_---1RG_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_06 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD0RG_1RA0LE_0LD0LF_1LE1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD0LG_1LA0RE_0RD0RF_1RE1RE_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_07 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD1RF_1RA0LE_1LD0LD_1RG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD1LF_1LA0RE_1RD0RD_1LG---_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_08 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD1RG_1RE1RA_1LB1LA_1LE0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD1LG_1LE1LA_1RB1RA_1RE0RF_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA0RD_1RA1LE_0LF0LG_---0LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RA0LD_1LA1RE_0RF0RG_---0RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1LE_1LC1RE_1RB0LC_0RD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1RE_1RC1LE_1LB0RC_0LD0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_11 : ~halts (TM_from_str "1RB0RE_0LB1RC_1RD0LE_1LA0RD_0LG1LF_0LA0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1LC_1LD0RE_1RA0LD_0RG1RF_0RA0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_12 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LG---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RG---_1LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_13 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RE0LD_1LC1RB_1RA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LC_1LE0RD_1RC1LB_1LA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2239_14 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RG_0RD0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LG_0LD0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2239_15 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1LA_0RD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1RA_0LD1LG_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2239_16 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RF_0RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LF_0LD0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2239_17 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2239_18 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2239_19 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA0LD_1LC1RF_0RD1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RD1RC_1LA0RD_1RC1LF_0LD1LF_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_20 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD1LC_1LE0RB_0RF0LB_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1RD1RC_1RE0LB_0LF0RB_1RD1LG_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_21 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1RD_1LE---_1RA0LF_0LC0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1LE1LD_1RE---_1LA0RF_0RC0RG_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_22 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RE_1RA1LD_1LF1RD_1RC0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LE_1LA1RD_1RF1LD_1LC0RG_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_23 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LE_1LE---_1RA1LF_0RG0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RE_1RE---_1LA1RF_0LG0RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2239_24 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1RA_1LB1LD_1RF1RE_0RG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1LA_1RB1RD_1LF1LE_0LG0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
