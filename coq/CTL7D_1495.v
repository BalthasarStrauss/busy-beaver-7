(* CTL7D_1495.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1495) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_00 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD1RF_0LA0LE_0RC0LB_---0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD1LF_0RA0RE_0LC0RB_---0LG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_01 : ~halts (TM_from_str "1RB1RC_1RC1RE_1RD0RG_1LE1LF_0RA0LD_0LE0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LE_1LD0LG_1RE1RF_0LA0RD_0RE0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_02 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0LC_0LE1LA_0LB0RC_0RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0RC_0RE1RA_0RB0LC_0LG0LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_03 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0RE_0RB0LE_1LC0LE_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0LE_0LB0RE_1RC0RE_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_04 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0RG_1RE0LE_0RF0LD_1LG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0LG_1LE0RE_0LF0RD_1RG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_05 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0RG_1RE0LE_1RF0LD_1LG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0LG_1LE0RE_1LF0RD_1RG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_06 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD0RG_1RE0LE_1RF0LD_1RC---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD0LG_1LE0RE_1LF0RD_1LC---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1495_07 : ~halts (TM_from_str "1RB1RC_1RC1RF_1RD0LC_1LE0LE_1LA1LE_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1LD0RC_1RE0RE_1RA1RE_---0LG_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_08 : ~halts (TM_from_str "1RB1RC_1RC1RF_1RD0LC_1LE1LG_1LA1LE_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1LD0RC_1RE1RG_1RA1RE_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_09 : ~halts (TM_from_str "1RB1RC_1RC1RF_1RD0LC_1LE1RG_1LA1LE_---0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1LD0RC_1RE1LG_1RA1RE_---0LD_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_10 : ~halts (TM_from_str "1RB1RC_1RC1RF_1RD0LC_1LE1RG_1LA1LE_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1LD0RC_1RE1LG_1RA1RE_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_11 : ~halts (TM_from_str "1RB1RC_1RC1RG_0RD0LF_0LD1RE_1LC1LB_1LE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_0LD0RF_0RD1LE_1RC1RB_1RE1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_12 : ~halts (TM_from_str "1RB1RC_1RC1RG_0RD0LF_0LE1RE_1LC1LB_1LE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_0LD0RF_0RE1LE_1RC1RB_1RE1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_13 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RA0LE_1RG0LD_1RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LA0RE_1LG0RD_1LA1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_14 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RA_1RE1LE_0LF0LD_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LA_1LE1RE_0RF0RD_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_15 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RF_1RA0LE_0RC0LD_0LF0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LF_1LA0RE_0LC0RD_0RF0LD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_16 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RF_1RA0LE_1RG0LD_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LF_1LA0RE_1LG0RD_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1495_17 : ~halts (TM_from_str "1RB1RC_1RC1RG_1RD0RA_1RE1LC_1LF0LE_1LC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1LD0LA_1LE1RC_1RF0RE_1RC1RE_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_18 : ~halts (TM_from_str "1RB1RD_0LB0LC_1LD1LB_0LE0LG_1RE0RF_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB0RC_1RD1RB_0RE0RG_1LE0LF_1RD1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_19 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RD0RG_1LE1RA_1LF0LF_1RC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB0RC_1LD0LG_1RE1LA_1RF0RF_1LC0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_20 : ~halts (TM_from_str "1RB1RD_0LB0RC_0LD0RF_1LE1RA_1LA0LB_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB0LC_0RD0LF_1RE1LA_1RA0RB_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_21 : ~halts (TM_from_str "1RB1RD_0LB1RC_0RD---_1LE0RE_0LF0LF_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_0LD---_1RE0LE_0RF0RF_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_22 : ~halts (TM_from_str "1RB1RD_0LB1RC_1RD---_1LE1RG_1RA0LF_0RD0LE_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1LD---_1RE1LG_1LA0RF_0LD0RE_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_23 : ~halts (TM_from_str "1RB1RD_0LC---_0RA0RD_1RE0LC_0LF0RF_1RC0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LA0LD_1LE0RC_0RF0LF_1LC0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1495_24 : ~halts (TM_from_str "1RB1RD_0LC---_0RA1RD_1LE1RC_0LF0RF_1LG1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LA1LD_1RE1LC_0RF0LF_1RG1RF_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
