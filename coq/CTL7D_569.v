(* CTL7D_569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_00 : ~halts (TM_from_str "1RB0RC_1LC0RD_0RC0LD_1RA1LE_1LF0LG_0RC0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_0LC0RD_1LA1RE_1RF0RG_0LC0RB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_01 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LD0RA_0LE1LD_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1RD0LA_0RE1RD_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_02 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_1LC1RE_1LF1LG_1RG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_1RC1LE_1RF1RG_1LG1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_03 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RG0RB_1LE1LA_1LF1LF_1LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LG0LB_1RE1RA_1RF1RF_1RB0RE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1LC_1RE0LG_0RF---_1RA0LD_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD1RC_1LE0RG_0LF---_1LA0RD_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_569_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LE0LD_1LC0LC_0RF1RG_1RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RE0RD_1RC0RC_0LF1LG_1LA0RE_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_06 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD0RG_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD0LG_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_07 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RD_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LD_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RG_1LC0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LG_1RC0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_09 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RG_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LG_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LE1RD_0LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RE1LD_0RG0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_11 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_0LE0RF_0RG---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_0RE0LF_0LG---_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_12 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_0LF1RF_1RA---_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_0RF1LF_1LA---_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_13 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_1RF1LC_0LC---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_1LF1RC_0RC---_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_14 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_1RF1RD_0LC---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_1LF1LD_0RC---_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_15 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LF0LD_1RA1LG_1LF---_1RF0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RF0RD_1LA1RG_1RF---_1LF0RG_0RC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_16 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LG0LD_1RA1LF_1RA---_0LC0RD_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RG0RD_1LA1RF_1LA---_0RC0LD_1LG0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_17 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RD1RA_1LE0LE_0LF1LD_0RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LD1LA_1RE0RE_0RF1RD_0LG0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_569_18 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RE1LD_1RA0LD_0RF1RD_1RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LE1RD_1LA0RD_0LF1LD_1LA0LG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_569_19 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RE1LD_1RA0LD_0RF1RD_1RA0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LE1RD_1LA0RD_0LF1LD_1LA0LG_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_569_20 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF0RD_1RC0LE_1LD1RG_1LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LF0LD_1LC0RE_1RD1LG_1RD0LA_0RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_21 : ~halts (TM_from_str "1RB0RC_1LC0RF_---1LD_1LE1LG_1LA0LD_1RB1RF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_---1RD_1RE1RG_1RA0RD_1LB1LF_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_1RE0LC_0RG0LF_1RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RD_1LE0RC_0LG0RF_1LA1LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_23 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_1RE0LC_0RG1RB_1RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RD_1LE0RC_0LG1LB_1LA1LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_569_24 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA1LD_1RE1RF_1RA1RE_---0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LA1RD_1LE1LF_1LA1LE_---0RG_1RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
