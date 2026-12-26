(* CTL7D_1559.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1559) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RE1LB_0RF1LG_---1RB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RC_1LE1RB_0LF1RG_---1LB_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RE1LB_0RF1LG_---1RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RC_1LE1RB_0LF1RG_---1LB_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RE1LB_1RF1LG_---0LB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RC_1LE1RB_1LF1RG_---0RB_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RE1LB_1RF1LG_---0LB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RC_1LE1RB_1LF1RG_---0RB_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE1LD_1RB1LC_1RA0LF_1RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RE1RD_1LB1RC_1LA0RF_1LB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE1LD_1RB1LC_1RD0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RE1RD_1LB1RC_1LD0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LF0RA_1LE0RG_0LF0LD_1RB0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RF0LA_1RE0LG_0RF0RD_1LB0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LG0RD_1RA1LE_0LF0LB_1LD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RG0LD_1LA1RE_0RF0RB_1RD0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LG0RD_1RA1LE_0LF0LB_1LD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RG0LD_1LA1RE_0RF0RB_1RD0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1559_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RA0LB_0LE0LD_1RE1RF_1LD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LA0RB_0RE0RD_1LE1LF_1RD0LG_0RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1559_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RA0LB_0LE0LD_1RE1RF_1LD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LA0RB_0RE0RD_1LE1LF_1RD1LG_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RA1LA_0LE0RG_0RB1LF_1LG---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LA1RA_0RE0LG_0LB1RF_1RG---_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RB1LC_1RA1LE_0LG0LF_1LD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LB1RC_1LA1RE_0RG0RF_1RD0RD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RE1LA_0LE0RG_0RB1LF_1LG---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LE1RA_0RE0LG_0LB1RF_1RG---_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1RC_0RB0RE_---1LF_0LG0RB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1LC_0LB0LE_---1RF_0RG0LB_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_15 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RC_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LC_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_16 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RC_1LG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LC_1RG1RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_17 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RD_0RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LD_0LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_18 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RD_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LD_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_19 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0LF1RD_1LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0RF1LD_1RD1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_20 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0RF1RC_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0LF1LC_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_21 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0RF1RD_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0LF1LD_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_22 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE1LA_0RB0LD_0RF1RD_1LD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RE1RA_0LB0RD_0LF1LD_1RD1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_23 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF0LD_1RE0LB_0LD---_1RG1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF0RD_1LE0RB_0RD---_1LG1RB_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1559_24 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1LD_0RE0LB_---1LB_0LG0LC_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1RD_0LE0RB_---1RB_0RG0RC_1RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
