(* CTL7D_2292.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2292) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1RE1LF_1RA0RC_0LG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1LE1RF_1LA0LC_0RG0LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2292_01 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1RA1RE_1LF0RG_0LA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1LA1LE_1RF0LG_0RA0RC_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1RA0LF_0RD1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1LA0RF_0LD1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LA0LD_1LE1LC_1RB0LB_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RA0RD_1RE1RC_1LB0RB_0LE0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RE0LD_1LE0LF_1RA1LE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LE0RD_1RE0RF_1LA1RE_1RG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_1RF1RG_0LG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_1LF1LG_0RG---_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_06 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LD_0RA---_0LF1LE_1RG0LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LE1RD_0LA---_0RF1RE_1LG0RG_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_1RB---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_1LB---_0LC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0LF_1RA0LA_0LG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0RF_1LA0RA_0RG1RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LF1LD_1LE0LC_1RA0LD_---1LG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RF1RD_1RE0RC_1LA0RD_---1RG_1LA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_1LC1LE_1LD1RA_1RC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_1RC1RE_1RD1LA_1LC1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0LD_1RA1LE_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0RD_1LA1RE_0LE1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_1LC0LD_1RF1RA_0LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_1RC0RD_1LF1LA_0RC1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_13 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD---_1RG0LE_1LD0LF_1LA1LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0RD---_1LG0RE_1RD0RF_1RA1RE_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_14 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RA_0LF1LB_1LA---_0LG0LB_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD1LA_0RF1RB_1RA---_0RG0RB_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_15 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RF_1LA0LG_1RF1LD_0LE0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1LF_1RA0RG_1LF1RD_0RE0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_16 : ~halts (TM_from_str "1RB0RE_1RC1RD_0LD---_1LA0RE_1LF1RB_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_0RD---_1RA0LE_1RF1LB_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_17 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD---_1LA0LG_0LF0RD_0LG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1LD---_1RA0RG_0RF0LD_0RG1RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_18 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0RD_1LE0LF_1RA0LD_1LA1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0LD_1RE0RF_1LA0RD_1RA1RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_19 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD0RC_1LE1LD_1RA0LC_0RG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD0LC_1RE1RD_1LA0RC_0LG0LE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_20 : ~halts (TM_from_str "1RB0RF_0LC---_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_21 : ~halts (TM_from_str "1RB0RF_0LC0LE_0LD1LC_1RA1LB_---0RD_0RF0RG_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0RD1RC_1LA1RB_---0LD_0LF0LG_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_22 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LD1LC_0RE0LE_1RA0LG_1RD0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0RD1RC_0LE0RE_1LA0RG_1LD0LF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2292_23 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LC1RD_1RA0LE_1LB0LD_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RC1LD_1LA0RE_1RB0RD_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2292_24 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RE_1LB0LD_1RA0RD_0LF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LE_1RB0RD_1LA0LD_0RF1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
