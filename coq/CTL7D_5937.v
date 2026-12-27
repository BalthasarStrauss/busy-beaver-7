(* CTL7D_5937.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5937) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_00 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1RD_1RC0RD_1LF1LC_0LB1LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE1LD_1LC0LD_1RF1RC_0RB1RG_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_01 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LG0RB_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RG0LB_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_02 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1RG0RB_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1LG0LB_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_03 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RB_0RB1LG_1LA0LD_1RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LB_0LB1RG_1RA0RD_1LB0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_04 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LG_0LE---_1LF1LC_1LG1RF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RG_0RE---_1RF1RC_1RG1LF_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_05 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LC0LD_0RA1LE_1LD0LE_1RG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RC0RD_0LA1RE_1RD0RE_1LG1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_06 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE1RG_1RA0RG_1RD0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0RB_1LE1LG_1LA0LG_1LD0RG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_0RE1RD_1LF1RG_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_0LE1LD_1RF1LG_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0RB1LF_0RE1RA_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0LB1RF_0LE1LA_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RB0LE_1LF---_1RB0LG_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LB0RE_1RF---_1LB0RG_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE1RE_0LB0LF_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_1RE1LE_0RB0RF_0RC1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0RC1LG_1LF1RC_---0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0LC1RG_1RF1LC_---0RG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LD1RD_1RF0LE_1LD1LC_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0RD1LD_1LF0RE_1RD1RC_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RE1LD_1LB0LD_0RD1RE_0RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0LE1RD_1RB0RD_0LD1LE_0LD0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LE1LD_1LB0LD_0RF---_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RE1RD_1RB0RD_0LF---_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LD_1LE1LG_1LF0LF_1LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RD_1RE1RG_1RF0RF_1RA0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5937_16 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_1LE0LB_0RA0LC_1RG---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_1RE0RB_0LA0RC_1LG---_0LE1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_17 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LG0LD_1LE1LD_0RB0LC_1RA0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RG0RD_1RE1RD_0LB0RC_1LA0RA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5937_18 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RE1LD_1LB0LB_0LA0RA_---1RC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0LE1RD_1RB0RB_0RA0LA_---1LC_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_19 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RG_1RE---_1LF1LA_0RA1LB_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LG_1LE---_1RF1RA_0LA1RB_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_20 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_0RA0LE_1LA1LC_1RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RC_0LA0RE_1RA1RC_1LA1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_21 : ~halts (TM_from_str "1RB0RG_0LC1RG_0LE0RD_0RB1LB_1LF1LC_0RA1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LG_0RE0LD_0LB1RB_1RF1RC_0LA1RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_22 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LE_1LC1LF_1LC0LE_0RA1LF_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RE_1RC1RF_1RC0RE_0LA1RF_1LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_23 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RC_1LE1LF_0LA1LB_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LC_1RE1RF_0RA1RB_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5937_24 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LD1RE_1RB---_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RD1LE_1LB---_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
