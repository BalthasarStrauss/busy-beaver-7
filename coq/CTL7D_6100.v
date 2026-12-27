(* CTL7D_6100.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6100) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_00 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LD0RE_1LD1RA_0RB0RF_0LG0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_0RD0LE_1RD1LA_0LB0LF_0RG0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_01 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LC1LD_1RA0LE_0RB0LF_0RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1RC1RD_1LA0RE_0LB0RF_0LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6100_02 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RD1LB_---0RA_0RG0RF_1LG1RF_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0LD1RB_---0LA_0LG0LF_1RG1LF_1RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_03 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RD1LB_0RA1RD_1RF0LD_---1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0LD1RB_0LA1LD_1LF0RD_---1LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LE0LC_0RF1LD_0RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RE0RC_0LF1RD_0LG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6100_05 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_0RE0LF_0LB0RG_1LD1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_0LE0RF_0RB0LG_1RD1LB_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_06 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_0LB1LD_1RA0LF_---1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LE0RD_0RB1RD_1LA0RF_---1RG_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF0RC_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_0LF0LC_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RD0LC_1RA1LD_1LD1LF_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LD0RC_1LA1RD_1RD1RF_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RA1LD_0LB0LC_1RF1RG_---0RC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LA1RD_0RB0RC_1LF1LG_---0LC_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6100_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RE0LD_1LC1LD_1RF0RA_---1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LE0RD_1RC1RD_1LF0LA_---1RG_0RE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LG0LD_1RE---_0RB0LC_1LE0RA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RG0RD_1LE---_0LB0RC_1RE0LA_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_12 : ~halts (TM_from_str "1RB1RE_1RC---_0LC1LD_0RE1LE_0RF0RG_1LD1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RC1RD_0LE1RE_0LF0LG_1RD1LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_13 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RA_---1LE_0RF0LB_1LF1LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD1LA_---1RE_0LF0RB_1RF1RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LC_0LC1RA_0RC0LF_0RB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RC_0RC1LA_0LC0RF_0LB1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_15 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LC_1RE1LB_---1LA_1LC0RA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RC_1LE1RB_---1RA_1RC0LA_1RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_16 : ~halts (TM_from_str "1RB1RF_0LC1RD_0RA1LD_1RE1LC_1RG0RF_1RD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LD_0LA1RD_1LE1RC_1LG0LF_1LD0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_17 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LB_1RD0RA_1LG0RF_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0RD1RB_1LD0LA_1RG0LF_0LA0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_18 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1LE1LG_1RF0LA_0RG0RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_---1RD_1RE1RG_1LF0RA_0LG0LA_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_19 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1RC_0RF1LE_1LB0LD_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1LC_0LF1RE_1RB0RD_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_21 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD1LB_1RE0LG_0RA1LA_---1RD_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RD1RB_1LE0RG_0LA1RA_---1LD_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_22 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1LE0LG_0LF0LE_1RA0LB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---0RD_1RE0RG_0RF0RE_1LA0RB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_23 : ~halts (TM_from_str "1RB1RF_1LC1LC_1LA1LD_1LE0RG_0RF0LD_---1RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_1RA1RD_1RE0LG_0LF0RD_---1LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6100_24 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD0LB_1RE0RE_0RA0LF_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD0RB_1LE0LE_0LA0RF_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
