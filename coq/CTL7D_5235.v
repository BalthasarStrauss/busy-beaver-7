(* CTL7D_5235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE0LD_1RA0LC_1RF0LG_0RD0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE0RD_1LA0RC_1LF0RG_0LD0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0LD_1LC1RB_0RA0RD_1LG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0RD_1RC1LB_0LA0LD_1RG---_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_0LE---_1RC1LB_0LE0RF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA1RD_0RE---_1LC1RB_0RE0LF_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF0LD_1LE0RG_0LC0LA_1LB---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LF0RD_1RE0LG_0RC0RA_1RB---_1LD1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF0LD_1LE0RG_0LC0LA_1LG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LF0RD_1RE0LG_0RC0RA_1RG---_1LD1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1RE0LA_1LC0RG_1LD1LF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1LE0RA_1RC0LG_1RD1RF_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LA_1RE0LA_1LD0RG_1LD1LF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RA_1LE0RA_1RD0LG_1RD1RF_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_07 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RB_1LE0RE_1LA1RG_1LB1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1LB_1RE0LE_1RA1LG_1RB1LF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LF0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RF0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RF_0LA0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LF_0RA0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_10 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RF_0LF0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LF_0RF0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_1RE0LD_0RF---_1LC1LA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LA_1LE0RD_0LF---_1RC1RA_0RB0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_12 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD0LA_0RG0RE_1RF---_1LC1RC_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD0RA_0LG0LE_1LF---_1RC1LC_0LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_13 : ~halts (TM_from_str "1RB0LG_0LC1LG_1LA1RD_0LE---_1RC0RF_1RE0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RG_1RA1LD_0RE---_1LC0LF_1LE0RF_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE0RA_1LF1RC_0LA1LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LE_1RE0LA_1RF1LC_0RA1RE_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_15 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE0RA_1LF1RC_0LA1LE_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LE_1RE0LA_1RF1LC_0RA1RE_0RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_16 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_1LE0LE_0LA0LD_0RA---_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_1RE0RE_0RA0RD_0LA---_1LF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_17 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LF_1RE0LE_1LC0RA_1LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RF_1LE0RE_1RC0LA_1RA1RB_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_18 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD1LC_1LE0RA_1LF0LE_0LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1LD1RC_1RE0LA_1RF0RE_0RA0RC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_19 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD0LA_1LC1RE_1LB1LC_1LG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_0LD0RA_1RC1LE_1RB1RC_1RG---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_20 : ~halts (TM_from_str "1RB0LG_1LC0LC_0LD1LB_1RE1LE_0RF---_0RA1RF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_0RD1RB_1LE1RE_0LF---_0LA1LF_0RA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1LB_0RA1LE_1LF---_1RA0LE_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1RB_0LA1RE_1RF---_1LA0RE_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_22 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE0LD_1LA1LD_1RF0LD_---1RG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE0RD_1RA1RD_1LF0RD_---1LG_0LE0LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5235_23 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA1LD_0RE0LD_1RB0LF_1LA---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA1RD_0LE0RD_1LB0RF_1RA---_0RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5235_24 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RE1LD_1LA0RE_---1RF_1LC1RC_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1LE1RD_1RA0LE_---1LF_1RC1LC_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
