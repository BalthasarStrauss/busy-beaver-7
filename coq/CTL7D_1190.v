(* CTL7D_1190.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1190) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_00 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD---_1RE0RG_1LA0RF_1RD0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_0RD---_1LE0LG_1RA0LF_1LD0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_01 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0LD_1RE0RB_1LA1RG_1LC0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0RD_1LE0LB_1RA1LG_1RC0RF_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1190_02 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RA_1RE0LD_1RC1RG_1RC0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LA_1LE0RD_1LC1LG_1LC0RD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_03 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RF_0RE0LF_1RC0RG_0LA1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LF_0LE0RF_1LC0LG_0RA1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_04 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LA_0RE0RG_1RC0RF_1LA0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RA_0LE0LG_1LC0LF_1RA0RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_05 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LA_0RE1RG_1RC0RF_1LA0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RA_0LE1LG_1LC0LF_1RA0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_06 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LE_0RE1RD_1LC0RC_0LC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RE_0LE1LD_1RC0LC_0RC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LG_0RE0RB_0LC---_1LC0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RG_0LE0LB_0RC---_1RC0RF_1RF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE0LF_1RC0RG_0LA1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE0RF_1LC0LG_0RA1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1190_09 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC0RB_1LE0LD_0LF0RC_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC0LB_1RE0RD_0RF0LC_1RA1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_10 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD---_0RE1RB_1RG0RF_1LA0LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD---_0LE1LB_1LG0LF_1RA0RG_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_11 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD---_1LE1RG_1LA0LF_1RE0LG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD---_1RE1LG_1RA0RF_1LE0RG_0LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_12 : ~halts (TM_from_str "1RB1LF_0RC1RD_1RD0LE_1LC1LG_1RA1LE_---0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1LD0RE_1RC1RG_1LA1RE_---0RG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_13 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LC1LD_1LA0RB_1LC0RB_0LG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RC1RD_1RA0LB_1RC0LB_0RG0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_14 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD0RG_0RE1LD_0LF0LB_1LA1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RD0LG_0LE1RD_0RF0RB_1RA1RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_15 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD0RG_0RE1LD_0LF0LF_1LA1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0RD0LG_0LE1RD_0RF0RF_1RA1RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_16 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD---_1LA1RD_0LA0RD_0LC0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD---_1RA1LD_0RA0LD_0RC0RG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_17 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD1RB_1LE---_1RF0LC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD1LB_1RE---_1LF0RC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_18 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0LA_0LB0RB_0RD0LA_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0RA_0RB0LB_0LD0RA_1RG0RA_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_19 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0LF_1RB0LC_0RF0RG_1RC0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0RF_1LB0RC_0LF0LG_1LC0RA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1190_20 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1RB1LE_1RF0LE_1RC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1LB1RE_1LF0RE_1LC0LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1190_21 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1RB1LG_1RF0LE_1RC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1LB1RG_1LF0RE_1LC0LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_22 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0LF_1RE0RD_1LE0LA_1LF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD0RF_1LE0LD_1RE0RA_1RF1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_23 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1RB_0LB---_1LA0RC_0LA0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD1LB_0RB---_1RA0LC_0RA0RG_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1190_24 : ~halts (TM_from_str "1RB1LF_0RC1RF_0RD---_1LD0LE_1RA0LA_0RG0LE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_0LD---_1RD0RE_1LA0RA_0LG0RE_0RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
