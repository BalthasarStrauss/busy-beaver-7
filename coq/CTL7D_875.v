(* CTL7D_875.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 875) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB1RF_1LD0LE_1RA0LA_---1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB1LF_1RD0RE_1LA0RA_---1LG_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_01 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RF_1LC1LE_0RG0LA_1RA0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LF_1RC1RE_0LG0RA_1LA0LE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0RG_---1RE_1RA0RF_1RG0LC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0LG_---1LE_1LA0LF_1LG0RC_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_03 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1LC_1LE1RD_1LF0LA_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1RC_1RE1LD_1RF0RA_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1LC_1LE1RD_1LF0LA_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1RC_1RE1LD_1RF0RA_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_05 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1RF_1LE1RD_0LE0LA_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1LF_1RE1LD_0RE0RA_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1RF_1LE1RD_0LE0LA_---1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1LF_1RE1LD_0RE0RA_---1LG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_875_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1RG_0RA0RE_1LG1LF_0LC0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1LG_0LA0LE_1RG1RF_0RC0RF_1RF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_1LD0LE_1RA0LA_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_1RD0RE_1LA0RA_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_875_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_1LD0LE_1RA0LA_1RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_1RD0RE_1LA0RA_1LE1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD1LC_1LE1RD_0LF0LA_---0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD1RC_1RE1LD_0RF0RA_---0RG_1LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD1LC_1LE1RD_0LF0LA_---0LG_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD1RC_1RE1LD_0RF0RA_---0RG_1LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0LA_1LE1RG_0LE0LF_1RA1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD0RA_1RE1LG_0RE0RF_1LA1RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_875_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LC_---0RB_1LE0LF_1RA0LG_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0RC_---0LB_1RE0RF_1LA0RG_0LF0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LC_---0RB_1LE0LF_1RA0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0RC_---0LB_1RE0RF_1LA0RG_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LC_1RF1LE_---0LA_1RD0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0RC_1LF1RE_---0RA_1LD0LG_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1LC_0RF1LE_1RA0LE_0RB0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1RC_0LF1RE_1LA0RE_0LB0LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RC_1LG0LA_0RF0LG_---0RB_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LC_1RG0RA_0LF0RG_---0LB_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_875_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_---0LE_1LC0LF_1RA0LA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LG_---0RE_1RC0RF_1LA0RA_0LF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LF_1LE1RB_0LF0LA_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RF_1RE1LB_0RF0RA_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_21 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RB_1LE1LD_0LA0LG_1RE0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD0LB_1RE1RD_0RA0RG_1LE0LD_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_22 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RG_1LF0LE_0LD1LD_0RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD0LG_1RF0RE_0RD1RD_0LA0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_23 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD1LC_1RE1LD_1RA0LC_1RE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD1RC_1LE1RD_1LA0RC_1LE1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_875_24 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0LA_0RE0LE_1LC---_1LE1RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0RA_0LE0RE_1RC---_1RE1LG_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
