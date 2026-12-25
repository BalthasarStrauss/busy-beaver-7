(* CTL7D_983.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 983) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RG0LD_1LE0LA_1RF1RC_0RB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LG0RD_1RE0RA_1LF1LC_0LB0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RB0LD_1LE0LA_1RF1RG_0RB0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_1LB0RD_1RE0RA_1LF1LG_0LB0LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RF0LD_0LE1LA_1LC1LG_---1RA_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_1LF0RD_0RE1RA_1RC1RG_---1LA_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RG0LD_1LE0LA_1RF1RC_0RB0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_1LG0RD_1RE0RA_1LF1LC_0LB0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_04 : ~halts (TM_from_str "1RB1LC_1LC0RB_1LF0RD_---1RE_1LF0RG_0LA0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LB_1RF0LD_---1LE_1RF0LG_0RA0RE_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_983_05 : ~halts (TM_from_str "1RB1LC_1LC0RB_1LF1LD_1RE1LG_1LB1RE_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LB_1RF1RD_1LE1RG_1RB1LE_1RG---_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_06 : ~halts (TM_from_str "1RB1LC_1LC0RC_0RG1LD_0RE1LE_1LG0RF_---0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_0LG1RD_0LE1RE_1RG0LF_---0RE_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_07 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RD0LC_0LE1RF_1RE1LA_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LD0RC_0RE1LF_1LE1RA_0LG0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_08 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RD1LB_---0RE_1RG0LF_0LE1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LD1RB_---0LE_1LG0RF_0RE1RF_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_---1LA_1RE1RD_0LF0RF_0LA1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_---1RA_1LE1LD_0RF0LF_0RA1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_---1LA_1RE1RD_1LF0RG_0LG1LF_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_---1RA_1LE1LD_1RF0LG_0RG1RF_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LA0LD_1LE0RF_1RC1LD_1RG---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RA0RD_1RE0LF_1LC1RD_1LG---_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LD1LB_1RE0LC_0RF---_0RC0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RD1RB_1LE0RC_0LF---_0LC0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE0LD_1LA0LC_1RE0RF_1RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE0RD_1RA0RC_1LE0LF_1LG1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_0RB1RA_1RF0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_0LB1LA_1LF0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_15 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_0RB1RA_1RF0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_0LB1LA_1LF0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LA1RA_1RA0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RA1LA_1LA0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_17 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RB1RA_0LD0LF_0RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1LB1LA_0RD0RF_0LE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_18 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RB1RA_1RF0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1LB1LA_1LF0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_983_19 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF0RB_1RE1LF_1LA1RA_0LG---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF0LB_1LE1RF_1RA1LA_0RG---_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_983_20 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF0RB_1RE1LG_1LA1RA_1RG---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF0LB_1LE1RG_1RA1LA_1LG---_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_21 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LG1LA_0LF0RE_1RD1RA_---0RB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RG1RA_0RF0LE_1LD1LA_---0LB_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_0LB1RE_0RF1RG_---1RC_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA0RB_0RB1LE_0LF1LG_---1LC_0LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE1LA_0RE1RD_1RF0LC_1RG0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE1RA_0LE1LD_1LF0RC_1LG0LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_983_24 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE1LA_0RE1RD_1RF0LC_1RG0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE1RA_0LE1LD_1LF0RC_1LG0LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
