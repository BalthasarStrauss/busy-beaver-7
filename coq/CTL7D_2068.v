(* CTL7D_2068.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2068) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA1LB_1LA1RE_1LC0RF_---1RA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1RA1RB_1RA1LE_1RC0LF_---1LA_0RD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RF1RD_1LE0RA_---1LF_1LG0LF_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1LF1LD_1RE0LA_---1RF_1RG0RF_0RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_02 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_0LE0RG_1RA1LB_0LG0LA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_---1RD_0RE0LG_1LA1RB_0RG0RA_1LE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_03 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LA0LC_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RA0RC_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_0RA0LG_0LE0RF_1RA---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0RD1RC_0LA0RG_0RE0LF_1LA---_1LD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_05 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_0LE1LG_1LC1RF_0RE1LA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RF_0RE1RG_1RC1LF_0LE1RA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2068_06 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0LG_1RE0RE_1LB1RA_0LE0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD0RG_1LE0LE_1RB1LA_0RE0RF_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_07 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD1LE_0LC---_1LF0LC_1RA0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD1RE_0RC---_1RF0RC_1LA0RE_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_08 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0LE_1LE0RF_1LC0LC_1RG---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0RE_1RE0LF_1RC0RC_1LG---_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_09 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1RF_1LE1LE_1LB0LD_---0RA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD1LF_1RE1RE_1RB0RD_---0LA_0RB1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_10 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1LC_1RE1LF_1LB0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1RC_1LE1RF_1RB0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_11 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RF_1RE1LA_1RF1LE_---0LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LF_1LE1RA_1LF1RE_---0RD_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2068_12 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RF_1LE0RE_1RA0LF_0LD0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RA1LF_1RE0LE_1LA0RF_0RD0RF_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2068_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_0LE0LC_1RA1LC_0RE1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RE_0RE0RC_1LA1RC_0LE1LF_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_14 : ~halts (TM_from_str "1RB0RG_1LC---_0LG0LD_1RE0LF_1LD0RA_1RC0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RG0RD_1LE0RF_1RD0LA_1LC0RD_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_15 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_1LD0RA_1LD1RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_1RD0LA_1RD1LG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_16 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_17 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LF1RD_1LE1LB_0RD0LB_1LG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RF1LD_1RE1RB_0LD0RB_1RG---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_18 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0RD_1LB1LD_1RB1RF_---1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE0LD_1RB1RD_1LB1LF_---1LA_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_19 : ~halts (TM_from_str "1RB0RG_1LC0LE_---1RD_1RF1LB_1RD0LD_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---1LD_1LF1RB_1LD0RD_1RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_20 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LD_1RA0LC_1LA1RF_1RE---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0RD_1LA0RC_1RA1LF_1LE---_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_21 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA0LD_1LE1RF_1RD1LB_0RC0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LA0RD_1RE1LF_1LD1RB_0LC0LD_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2068_22 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LA_0RA1RB_0LC0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RA_0LA1LB_0RC0LF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2068_23 : ~halts (TM_from_str "1RB0RG_1LC0RB_0RE0LD_1RA0LC_0LB0LF_1LD---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0LE0RD_1LA0RC_0RB0RF_1RD---_0LD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2068_24 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LE0LD_0LC1LB_1LF---_1RA0LF_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RE0RD_0RC1RB_1RF---_1LA0RF_1LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
