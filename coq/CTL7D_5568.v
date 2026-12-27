(* CTL7D_5568.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5568) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5568_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE0LF_0RB0LE_---1LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RG0RD_1RE0RF_0LB0RE_---1RG_0RA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_0LC0LF_1RA1LD_---1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_0RC0RF_1LA1RD_---1RG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RE0LD_1RA1LE_0LF0RF_0RD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LE0RD_1LA1RE_0RF0LF_0LD0RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RB1LC_---1RE_1RA0LF_0RD1LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LB1RC_---1LE_1LA0RF_0LD1RF_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_0RC0LE_0LA0LF_1RD0LD_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_0LC0RE_0RA0RF_1LD0RD_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_05 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RF_1LD0LE_0LE1RB_1LF0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LF_1RD0RE_0RE1LB_1RF0LA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_06 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RF_1LD0LE_0LE1RB_1LF0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LF_1RD0RE_0RE1LB_1RF0LA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RC_1LF0RE_0LA1LB_0LD1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LC_1RF0LE_0RA1RB_0RD1RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_0LE0LC_1RA1RG_1RE1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_0RE0RC_1LA1LG_1LE1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_09 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD1RA_0LE0LD_1LF0LA_1RE1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_0LD1LA_0RE0RD_1RF0RA_1LE1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5568_10 : ~halts (TM_from_str "1RB1LA_0LC0RE_1LD1RD_1RC0LA_1RF0LD_---0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_1RD1LD_1LC0RA_1LF0RD_---0LG_0LB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_11 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LA1LD_1RC0LC_0RF1RG_---0RA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1RA1RD_1LC0RC_0LF1LG_---0LA_1RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_12 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_0LD1RA_1LE0RF_0RA0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_0RD1LA_1RE0LF_0LA0LG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_13 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LD1RC_0RA1LE_0LF1LF_1LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1RD1LC_0LA1RE_0RF1RF_1RG0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_---1RD_1RE0LG_0LF0RF_0RA1RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_---1LD_1LE0RG_0RF0LF_0LA1LA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG0LD_0LE0LC_0RF1LD_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG0RD_0RE0RC_0LF1RD_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_16 : ~halts (TM_from_str "1RB1LA_1RC0RC_0RD0LE_1LD0LA_1RF1LF_0RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0LD0RE_1RD0RA_1LF1RF_0LG1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5568_17 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LB1RB_1RF1LE_1RD0LA_---0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RB1LB_1LF1RE_1LD0RA_---0LG_0LB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_18 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RB_0RA0LE_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LB_0LA0RE_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_19 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RF1RD_1RE1RF_1LA0RA_0RG0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LF1LD_1LE1LF_1RA0LA_0LG0LD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_20 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_1RE0LB_---1LF_1LA0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_1LE0RB_---1RF_1RA0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_21 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RE1RA_0RE0LG_1LD0RF_1RC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1LE1LA_0LE0RG_1RD0LF_1LC1LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RF1LD_1LA1LG_---0LD_0RA1RF_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LF1RD_1RA1RG_---0RD_0LA1LF_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_23 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RD0LC_1RA0RE_1LF1RE_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0LD0RC_1LA0LE_1RF1LE_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5568_24 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD1RA_1LE0RE_1RF1LE_---0LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD1LA_1RE0LE_1LF1RE_---0RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
