(* CTL7D_678.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 678) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RC1LB_---0RA_1LG0RF_0LF1LC_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1LC1RB_---0LA_1RG0LF_0RF1RC_0RE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LA0LA_0RB0RF_1LG0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RD_1RA0RA_0LB0LF_1RG0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1LE1LD_1RF0RC_1RA0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1RE1RD_1LF0LC_1LA0RB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1LE1LD_1RF0RC_1RA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1RE1RD_1LF0LC_1LA1LF_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LD_1RG0RF_1RA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RD_1LG0LF_1LA1RG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1LA0LC_0LA0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1RA0RC_0RA0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF1LD_1LA0LC_0RG1RF_0RC1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RF1RD_1RA0RC_0LG1LF_0LC1LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LG0LD_1LA1LF_1RA0LE_1RF0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RG0RD_1RA1RF_1LA0RE_1LF0RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RA0LD_1LB0LG_0RF1LE_1LD1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LA0RD_1RB0RG_0LF1RE_1RD1RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD1LC_---1RA_1LF1RC_1LG1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD1RC_---1LA_1RF1LC_1RG1RG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RE0LD_1LC0LE_0LG1RF_1RG---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LE0RD_1RC0RE_0RG1LF_1LG---_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RG0LD_1LE1LD_1RF0RC_1RA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LG0RD_1RE1RD_1LF0LC_1LA0RB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RG0LD_1LE1LD_1RF0RC_1RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LG0RD_1RE1RD_1LF0LC_1LA1LF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RG0LD_1LE1LD_1RF0RC_1RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1LG0RD_1RE1RD_1LF0LC_1LA1LF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1LD_1RE0LE_1RA0LF_0RD1LG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_---1RD_1LE0RE_1LA0RF_0LD1RG_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_678_15 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LB_1RE0LA_1RA1RD_---1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD1RB_1LE0RA_1LA1LD_---1RG_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_16 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_0LE1LC_1RA0RG_0RB0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_0RE1RC_1LA0LG_0LB0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_17 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RG1LD_1RA0LF_---1RF_1RG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LG1RD_1LA0RF_---1LF_1LG0RD_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_18 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LB_0RA0LG_1RD1RF_0RB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RB_0LA0RG_1LD1LF_0LB0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_0LE0LC_1RE0RB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_0RE0RC_1LE0LB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_1RE1LC_1RA0LE_0RG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_1LE1RC_1LA0RE_0LG1LC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_21 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0RD_0LE1LB_1RF1RA_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0LD_0RE1RB_1LF1LA_0LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_1RA0LF_1RD0RC_1LG0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_1LA0RF_1LD0LC_1RG0RC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0RG_1RA0LC_1LB1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0LG_1LA0RC_1RB1LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_678_24 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_1LB0LD_1RA1LF_1RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1RD_1RB0RD_1LA1RF_1LG1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
