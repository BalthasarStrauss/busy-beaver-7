(* CTL7D_5132.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5132) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_00 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RF_0RD1LE_0LA---_0RG0LB_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LF_0LD1RE_0RA---_0LG0RB_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5132_01 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD0RB_1RE0LA_1LF0LG_1LD0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD0LB_1LE0RA_1RF0RG_1RD0RE_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_0LE---_0LA1LE_1LE1LG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_0RE---_0RA1RE_1RE1RG_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LG_1LE1RB_0LA---_0RE0LC_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RG_1RE1LB_0RA---_0LE0RC_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_04 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC0LD_1RE0LG_1RA1RB_1RD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC0RD_1LE0RG_1LA1LB_1LD1RF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5132_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE0LD_1RF1LG_0RC0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE0RD_1LF1RG_0LC0LE_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RA0RE_1RB0LB_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_1LA0LE_1LB0RB_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LB_0RA1RA_1LG1RE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1RB_0LA1LA_1RG1LE_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE1LD_0RE0LA_1RA0LF_0LC---_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LE1RD_0LE0RA_1LA0RF_0RC---_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RG0RE_0RA---_0LD0RE_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LG0LE_0LA---_0RD0LE_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE1LD_1LC0LC_0RA0LE_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RE1RD_1RC0RC_0LA0RE_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LA_1RE1LF_0RF1RA_1LG0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RA_1LE1RF_0LF1LA_1RG0RG_0RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_12 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RG_0RA1LE_1LC1LF_1LB---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LG_0LA1RE_1RC1RF_1RB---_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_1RG1LD_1RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_1LG1RD_1LB1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RE_---1LC_1RA1LF_0RF1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1LE_---1RC_1LA1RF_0LF1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_15 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RA_1RE0RG_1LA0LC_1RA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD1LA_1LE0LG_1RA0RC_1LA0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_16 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RE_1LA0LD_0RE1RD_1LG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LE_1RA0RD_0LE1LD_1RG---_0LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RG_0RA1LE_0RA0LB_0LD---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LG_0LA1RE_0LA0RB_0RD---_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_18 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_1LC0LF_1RA0RB_1LE0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_1RC0RF_1LA0LB_1RE0RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_19 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LC1RB_1LA1LE_1LF1LC_0LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RC1LB_1RA1RE_1RF1RC_0RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_20 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LA_0LD1LA_1RF---_1LA1RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0RA_0RD1RA_1LF---_1RA1LA_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5132_21 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LF_1LB0RG_0RC0LE_1LA---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RF_1RB0LG_0LC0RE_1RA---_0RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_22 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE1LD_0RC1LD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE1RD_0LC1RD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_23 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RF0LD_0LE---_1RF1LA_1RA1RC_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LF0RD_0RE---_1LF1RA_1LA1LC_1LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5132_24 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE0LD_1LE0LC_1RF---_1RB1LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE0RD_1RE0RC_1LF---_1LB1RG_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
