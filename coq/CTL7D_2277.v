(* CTL7D_2277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_00 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RF_1LB1LE_1RE0LB_1RG---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LF_1RB1RE_1LE0RB_1LG---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2277_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG0LE_1RF1LE_0RA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG0RE_1LF1RE_0LA1RD_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2277_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_0RF1LE_1LA0LB_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_0LF1RE_1RA0RB_0LD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_03 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RF_0LE1LC_1RA1LE_1RE1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LF_0RE1RC_1LA1RE_1LE1RB_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_04 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RG_1LF1LE_---1LD_0LG0LF_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LG_1RF1RE_---1RD_0RG0RF_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_05 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1LE0RG_1RF0LF_1RB0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1RE0LG_1LF0RF_1LB0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_06 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RE1RD_0RE1RG_1LF0RC_1LA1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LE1LD_0LE1LG_1RF0LC_1RA1RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_07 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_0LB---_0RA0LG_1LG1RF_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_0RB---_0LA0RG_1RG1LF_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RB_1LE0LA_0LF0LF_1RC1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LB_1RE0RA_0RF0RF_1LC1RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_09 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD1RE_0LA0RD_1RF0RG_0RC1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD1LE_0RA0LD_1LF0LG_0LC1LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_10 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_0LE1LG_1LF1RE_0LA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_0RE1RG_1RF1LE_0RA1RF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LD0LC_1RD0RE_1LB1RE_1LG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0RD0RC_1LD0LE_1RB1LE_1RG1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA1RG_0RA1RD_1RE0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LF0RD_1RA1LG_0LA1LD_1LE0LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_0LE0LA_1RA1LG_---1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_0RE0RA_1LA1RG_---1LG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_14 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA1RA_1RE---_1LF0RC_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA1LA_1LE---_1RF0LC_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_15 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LE0LD_1LC0LD_1RA1LE_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RE0RD_1RC0RD_1LA1RE_0LE1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_16 : ~halts (TM_from_str "1RB0LB_1RC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LA_1RE1LG_0RF0RG_1LG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RA_1LE1RG_0LF0LG_1RG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_18 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RE_1RG0LA_0RF---_0LG1RD_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LE_1LG0RA_0LF---_0RG1LD_1RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_19 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RA_1LE1LB_0RF0LA_0RG1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LA_1RE1RB_0LF0RA_0LG1LF_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2277_20 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_0LA0LA_0RD0RF_1RF0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_0RA0RA_0LD0LF_1LF0RG_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_21 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LA_0RE0RC_1LA0LG_0LE1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0RA_0LE0LC_1RA0RG_0RE1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2277_22 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0LA_1LE0RD_0LB1LF_1RF1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD0RA_1RE0LD_0RB1RF_1LF1RA_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_23 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RF_0RF0LE_---0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD0LF_0LF0RE_---0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2277_24 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1RA_1LA0LD_1LF0RG_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD1LA_1RA0RD_1RF0LG_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
