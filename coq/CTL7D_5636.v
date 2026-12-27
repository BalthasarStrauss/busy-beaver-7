(* CTL7D_5636.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5636) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RD_0LA0RD_1LF1LG_1LA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LD_0RA0LD_1RF1RG_1RA0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RC_1RA0LG_---0LF_0RA0LC_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LC_1LA0RG_---0RF_0LA0RC_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_02 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RF1LA_0RA1RA_1LG0LC_0RG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_1LF1RA_0LA1LA_1RG0RC_0LG---_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_---1LD_1LA0LA_1LG0RF_0RB1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_---1RD_1RA0RA_1RG0LF_0LB1LF_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RB1LD_0RA0LA_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LB1RD_0LA0RA_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0LF_1LE1RB_1LC0LG_1LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0RF_1RE1LB_1RC0RG_1RA1RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_06 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LB---_1RF0LE_1LF0LG_1RB1RA_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RB---_1LF0RE_1RF0RG_1LB1LA_0LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RG_---0RA_0LE1RA_1LF0RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LG_---0LA_0RE1LA_1RF0LC_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RF_1LA1LF_0RF1RE_1LG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LF_1RA1RF_0LF1LE_1RG0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RB_0RA1LE_---0LF_1LG1LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LB_0LA1RE_---0RF_1RG1RF_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_10 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LA1RD_1RE1RC_0RC---_1LG0LF_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RA1LD_1LE1LC_0LC---_1RG0RF_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LE1RB_0LA0LE_0LB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LB_1RE1LB_0RA0RE_0RB0RG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LD_1RE1LA_1LF1RE_1LG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0RD_1LE1RA_1RF1LE_1RG1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_13 : ~halts (TM_from_str "1RB1LF_1LC0LG_0RD0LC_1LB0RE_0RF1RE_1RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_0LD0RC_1RB0LE_0LF1LE_1LA1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_14 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RB0LD_1LE0LC_0RF0LA_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1LB0RD_1RE0RC_0LF0RA_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_15 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LD0RC_1RE0LA_1LB1RC_0LD0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_1RD0LC_1LE0RA_1RB1LC_0RD0RF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_16 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RF_1LE0LG_0LA0LE_0LE0RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LF_1RE0RG_0RA0RE_0RE0LG_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5636_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RG_1LE0LA_1LA---_0RB0LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0LG_1RE0RA_1RA---_0LB0RD_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1RF_1LE1RC_0LA0LE_0LE0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD1LF_1RE1LC_0RA0RE_0RE0LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_19 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD---_1LB0RE_1RF0LF_0RC0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD---_1RB0LE_1LF0RF_0LC0RA_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_20 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RG_0RE1RG_1LF---_1LB1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LG_0LE1LG_1RF---_1RB1RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_21 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0LD0RA_1LF0LG_0LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD0LB_0RD0LA_1RF0RG_0RE0RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_22 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1LA_0LE1LA_0RF---_0LA0RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LE1RA_0RE1RA_0LF---_0RA0LB_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA0RD_0RE1LD_0RB1RF_1RE0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA0LD_0LE1RD_0LB1LF_1LE0RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5636_24 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RD_1RE1RD_1LF1RE_0LA0LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LD_1LE1LD_1RF1LE_0RA0RG_0RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
