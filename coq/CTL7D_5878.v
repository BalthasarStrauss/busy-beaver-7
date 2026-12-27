(* CTL7D_5878.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5878) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_00 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RG0RA_1LE1RA_0RC0LF_0LE0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LG0LA_1RE1LA_0LC0RF_0RE0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_1LF0RA_---0LF_1RC1LG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0RB_1RF0LA_---0RF_1LC1RG_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_02 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE1LF_1LB1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE1RF_1RB1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_03 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RF_1LE0LA_0LF0LF_0RB0LG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LF_1RE0RA_0RF0RF_0LB0RG_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_0RE1LB_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LA_1LC0RE_0LE1RB_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_05 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LC1RA_1LE1RF_---0LA_1RC0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RC1LA_1RE1LF_---0RA_1LC0RG_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RG_1RG0LE_---1LF_1LC0LF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LG_1LG0RE_---1RF_1RC0RF_1LF1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_07 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD0LF_1LE0RD_1RA0LB_---0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_1RD0RF_1RE0LD_1LA0RB_---0RG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_08 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_1RA1RF_0RF1LE_1RD0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_1LD1RB_1LA1LF_0LF1RE_1LD0RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5878_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1RA_1LB0LF_1LD0RB_0LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1LA_1RB0RF_1RD0LB_0RC1RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_10 : ~halts (TM_from_str "1RB1RE_0RC0RF_1RD---_0LA0LF_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1LD---_0RA0RF_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_11 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD1RG_1LA0RA_---0RD_0LD1LB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1LD1LG_1RA0LA_---0LD_0RD1RB_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_12 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LB1LC_1LD1RA_0RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RB1RC_1RD1LA_0LE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB0LD_0LE0LG_0RF1LD_0RB---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LB0RD_0RE0RG_0LF1RD_0LB---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LE0LF_1RA0LB_1LG1LD_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1RE0RF_1LA0RB_1RG1RD_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5878_15 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LE1LD_0LB0LD_1RA1LG_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RE1RD_0RB0RD_1LA1RG_1LA1LB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_16 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LE0LD_1LB---_0LF0LC_0RA1RF_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1RE0RD_1RB---_0RF0RC_0LA1LF_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF0LD_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_0LF0RD_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5878_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RE0LD_1LC1LD_1RF0RA_---1RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LE0RD_1RC1RD_1LF0LA_---1LG_0RE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_19 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RA_1LB1LD_1LE0LF_1RG1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LA_1RB1RD_1RE0RF_1LG1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_20 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD1RC_1RF0LE_0RF0LC_1LE1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RD1LC_1LF0RE_0LF0RC_1RE1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_21 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LD_1LE0RG_0RF0LD_---1RA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1RD_1RE0LG_0LF0RD_---1LA_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_1RD1LE_0RB0LF_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_1LD1RE_0LB0RF_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5878_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1RD0RE_0LD0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_1LD0LE_0RD0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5878_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LE1LD_0LB0LD_1RA0LG_1RA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RE1RD_0RB0RD_1LA0RG_1LA1LF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
