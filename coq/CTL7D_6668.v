(* CTL7D_6668.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6668) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_00 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LD1RB_0LE1LD_0RB1LF_---0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RD1LB_0RE1RD_0LB1RF_---0RG_0RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_01 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB0LE_0RF0LA_1LB0RA_1LE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RB0RE_0LF0RA_1RB0LA_1RE0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB0LE_0RF0LA_1LB0RA_1LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RB0RE_0LF0RA_1RB0LA_1RE1LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_03 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LE_1LC1RF_0LA0LC_1RG1RB_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RE_1RC1LF_0RA0RC_1LG1LB_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6668_04 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE1RA_1LF1LB_0LC0RA_0RF1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RD_1LE1LA_1RF1RB_0RC0LA_0LF1LG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6668_05 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RG0RD_---1RE_1LF0LE_0RB0LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_0LG0LD_---1LE_1RF0RE_0LB0RE_1LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_0LG1LE_1LB0RF_---0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_0RG1RE_1RB0LF_---0LB_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RF_0RE0LD_1LA0RC_0RG---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LF_0LE0RD_1RA0LC_0LG---_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_08 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LB_1LF1RC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RB_1RF1LC_1RE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RE_0LA0LF_1RF0LF_1LE0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LE_0RA0RF_1LF0RF_1RE0RG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6668_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RE_0RE---_1RF0RC_0LG1RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LE_0LE---_1LF0LC_0RG1LB_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_11 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RE_1LC0LG_0RG0LA_1LC0LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LE_1RC0RG_0LG0RA_1RC0RF_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6668_12 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RD1RC_1RE0RF_1LD---_0RC1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LD1LC_1LE0LF_1RD---_0LC1RG_0RF1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_13 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LF0RD_1LE0RC_0RB0LA_1RD0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1RF0LD_1RE0LC_0LB0RA_1LD0RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_14 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD---_1RE0LB_0RF0LE_1LF0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD---_1LE0RB_0LF0RE_1RF0LB_0RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_15 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA1RB_1LE0RE_1RD0LF_1RA1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA1LB_1RE0LE_1LD0RF_1LA1RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6668_16 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0RF0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0LF0RA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_17 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD---_1RE0RD_0RF0LE_1LF0RB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD---_1LE0LD_0LF0RE_1RF0LB_0RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_18 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RE_1LB1LD_1RF0RG_---1LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LE_1RB1RD_1LF0LG_---1RE_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RC0LE_1LB0LC_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LC0RE_1RB0RC_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_20 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_1LE1LF_1RD0RC_---0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LA1RD_1RE1RF_1LD0LC_---0RC_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_21 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RA1LD_1LE1LG_0LC0RC_0LE0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0LA1RD_1RE1RG_0RC0LC_0RE0RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_22 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1RC0LE_1RD0LD_1LG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1LC0RE_1LD0RD_1RG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_23 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RB_1LE---_0RF0LF_1RA0LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1LB_1RE---_0LF0RF_1LA0RG_0RE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6668_24 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD0RA_1LB1LG_---0LF_1LB1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD0LA_1RB1RG_---0RF_1RB1RF_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
