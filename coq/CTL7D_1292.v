(* CTL7D_1292.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1292) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_00 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LD0LD_1RE0LC_0RF0RC_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1RD0RD_1LE0RC_0LF0LC_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_01 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RA1LD_0LE0LC_0LF0LA_1RF0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1LA1RD_0RE0RC_0RF0RA_1LF0LD_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_02 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RD0LD_0RE0RF_1LB0RC_1LE1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1LD0RD_0LE0LF_1RB0LC_1RE1LD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_03 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RD1LC_0RE1RD_1LF1RE_0LC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1LD1RC_0LE1LD_1RF1LE_0RC1RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_04 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RE0LD_1LB0LA_0RF1RE_---0RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LE0RD_1RB0RA_0LF1LE_---0LA_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_05 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RE1LD_0RB0LD_1RA1RF_0RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LE1RD_0LB0RD_1LA1LF_0LA1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_06 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RE0LD_1RC0LF_1LF0RC_1RE1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1LE0RD_1LC0RF_1RF0LC_1LE1RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_07 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RE1LD_0LE0LD_0RF1RA_1RA---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1LE1RD_0RE0RD_0LF1LA_1LA---_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_08 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RF0LD_1RE0LB_1RF1RD_1LA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1LF0RD_1LE0RB_1LF1LD_1RA0LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_09 : ~halts (TM_from_str "1RB1LG_1LC1LC_---0LD_1RE0LE_1RF1LC_1LA0LG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_---0RD_1LE0RE_1LF1RC_1RA0RG_0LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_10 : ~halts (TM_from_str "1RB1LG_1LC1LC_1LD0LC_1RE1LA_---0RF_1LD1RF_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_1RD0RC_1LE1RA_---0LF_1RD1LF_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_11 : ~halts (TM_from_str "1RB1LG_1LC1LC_1RA1LD_0LE1LB_1RF0LA_0RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_1LA1RD_0RE1RB_1LF0RA_0LF0LC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_12 : ~halts (TM_from_str "1RB1LG_1LC1LD_0RB0LD_0LE0RF_1RA0LA_1LB1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_0LB0RD_0RE0LF_1LA0RA_1RB1LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_13 : ~halts (TM_from_str "1RB1LG_1LC1LD_0RB0LD_0LE0RF_1RA0LA_1LB1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_0LB0RD_0RE0LF_1LA0RA_1RB1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_14 : ~halts (TM_from_str "1RB1LG_1LC1LD_0RF1LA_0LB0LE_1RC1LB_1RF0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_0LF1RA_0RB0RE_1LC1RB_1LF0LA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_15 : ~halts (TM_from_str "1RB1LG_1LC1LD_1RA0LD_0LE0RF_1RA0LA_1LB1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_1LA0RD_0RE0LF_1LA0RA_1RB1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_16 : ~halts (TM_from_str "1RB1LG_1LC1LD_1RD0LB_1RE0RC_1RA0RF_0RA---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_1LD0RB_1LE0LC_1LA0LF_0LA---_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1292_17 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RG1LD_0LE---_1LF0LB_1RG0RC_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0LG1RD_0RE---_1RF0RB_1LG0LC_1RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_18 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0LC_1LA0LB_1RB0RF_0RD1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0RC_1RA0RB_1LB0LF_0LD1LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_19 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RE0LD_0LB1RF_---1RA_1LB0RD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1LE0RD_0RB1LF_---1LA_1RB0LD_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_20 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LA1LD_1RE0LC_1RF0RF_0LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RA1RD_1LE0RC_1LF0LF_0RA1LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RF0LD_1LA1LE_1RF1LE_---1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0LF0RD_1RA1RE_1LF1RE_---1LG_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LF0RD_---1RE_1RC0LF_0RA0LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1RF0LD_---1LE_1LC0RF_0LA0RG_0RF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LF1LD_0RE0LC_1LC1RD_1RB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1RF1RD_0LE0RC_1RC1LD_1LB0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1292_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_0LC1RF_0LF0LC_0RA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_0RC1LF_0RF0RC_0LA1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
