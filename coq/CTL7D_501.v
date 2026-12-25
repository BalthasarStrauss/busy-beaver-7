(* CTL7D_501.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 501) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_0RF1LE_1LA0LB_0RC0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_0LF1RE_1RA0RB_0LC0RF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_0RF1LE_1LA0LB_0RC0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_0LF1RE_1RA0RB_0LC0RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_0RF1LE_1LA0LB_0RC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_0LF1RE_1RA0RB_0LC1LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_0RF1LE_1LA0LB_0RC1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_0LF1RE_1RA0RB_0LC1LE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RF1RB_0RE1RC_1LF1LG_0LA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LF1LB_0LE1LC_1RF1RG_0RA1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA1RF_1RF0RF_0RA0LC_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---0RD_1RA1LF_1LF0LF_0LA0RC_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LA0LC_0RG0RF_0RC1RB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_1RA0RC_0LG0LF_0LC1LB_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1RA1LG_1RC---_0RD1RA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1LA1RG_1LC---_0LD1LA_0RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF1RD_1LD0RE_0LC1RC_1LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF1LD_1RD0LE_0RC1LC_1RG---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RA0LA_0LF0RC_---1RC_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0LA0RA_0RF0LC_---1LC_1RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RA1LC_1RF0RC_1LD---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0LA1RC_1LF0LC_1RD---_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_1LC0LD_0LA0RF_0RA---_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_1RC0RD_0RA0LF_0LA---_1LF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RD1LE_1RF1RA_---0RE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LD1RE_1LF1LA_---0LE_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_501_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_1RC0LC_0RF1RG_0RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RB_1LC0RC_0LF1LG_0LA0LC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1LA1LF_1RA0RB_1RC0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1RA1RF_1LA0LB_1LC0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_501_16 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1LB_1LA0LF_0RB1RE_---0LA_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1RB_1RA0RF_0LB1LE_---0RA_0LE0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_17 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LG0RD_0RF1LA_1LE0RC_0LB---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RG0LD_0LF1RA_1RE0LC_0RB---_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_18 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RA0LD_1LA1RF_1RD---_0RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LA0RD_1RA1LF_1LD---_0LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_19 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1RE1LC_0LE1RF_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1LE1RC_0RE1LF_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RB1LD_1RE1LC_0RA1RF_0RC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LB1RD_1LE1RC_0LA1LF_0LC1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_21 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_1RD0RE_0LF1RA_0LG---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD0RC_1LD0LE_0RF1LA_0RG---_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_22 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_1RD0RE_0LF1RA_1LE---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD0RC_1LD0LE_0RF1LA_1RE---_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_0LE1LD_1RF1LA_1RA1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_0RE1RD_1LF1RA_1LA1LG_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_501_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_---0LD_0RE1LD_1RF1LA_1RA1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---0RD_0LE1RD_1LF1RA_1LA1LG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
