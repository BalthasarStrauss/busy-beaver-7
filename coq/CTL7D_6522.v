(* CTL7D_6522.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6522) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_00 : ~halts (TM_from_str "1RB0LC_1LC---_1LD1LC_0RE1RA_1RG0RF_1RA1RE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD1RC_0LE1LA_1LG0LF_1LA1LE_0LF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_01 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LA0LC_1RF0RE_---1RD_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1RA0RC_1LF0LE_---1LD_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6522_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LC_---0LE_0RF1LE_1RG0LB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RC_---0RE_0LF1RE_1LG0RB_1LB1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LA_---1LC_1RF1RA_1RG1RE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RA_---1RC_1LF1LA_1LG1LE_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_04 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0RG_0RB0LA_1RD0RA_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_---1RD_1RE0LG_0LB0RA_1LD0LA_0LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6522_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1LG_0LE0LC_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1RG_0RE0RC_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_06 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1LC_0RE1LC_0RF0LF_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RD1RC_0LE1RC_0LF0RF_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_07 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_08 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LD1LE_1LB0LC_0RA1RF_0RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RD1RE_1RB0RC_0LA1LF_0LG0LE_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_1LE1LD_1RF1LG_---0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LF_1RE1RD_1LF1RG_---0LA_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RF_0LA0RE_1LD1RD_1RG---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RB0LF_0RA0LE_1RD1LD_1LG---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RA_1LA0RC_1RG0LF_---1LC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LA_1RA0LC_1LG0RF_---1RC_0LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_0RE0RD_0LC0LE_1RG---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_0LE0LD_0RC0RE_1LG---_0LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RG_1LA0RA_1LD0LB_1RE0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD0LG_1RA0LA_1RD0RB_1LE0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LC0RB_0LA0LA_0LF1LB_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RC0LB_0RA0RA_0RF1RB_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_15 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD0RE_1LE0LA_0RA1LA_0LG---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD0LE_1RE0RA_0LA1RA_0RG---_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_16 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LB1RD_---0RE_1RC0LA_1RB1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RB1LD_---0LE_1LC0RA_1LB1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0LD_1LA0LD_1LF0RB_1RG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0RD_1RA0RD_1RF0LB_1LG0RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE0RD_0RF1RC_0LA0RG_1LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE0LD_0LF1LC_0RA0LG_1RA1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_19 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1RE0RA_1LA1LE_1LD0LE_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_1LE0LA_1RA1RE_1RD0RE_1LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_20 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RG_1LE1LA_1RD1LE_0LA0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0LG_1RE1RA_1LD1RE_0RA0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_21 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1RC1LE_0LD1RA_1LG0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1LC1RE_0RD1LA_1RG0LG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6522_22 : ~halts (TM_from_str "1RB0LG_0LC0RG_1RD0LD_1LE1LD_1RF1RC_1LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_1LD0RD_1RE1RD_1LF1LC_1RG1LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_23 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD0LC_1LE0RB_0LB0RF_1LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LD0RC_1RE0LB_0RB0LF_1RA0RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6522_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB0LD_1RE0LA_1RF---_0RA1RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LB0RD_1LE0RA_1LF---_0LA1LA_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
