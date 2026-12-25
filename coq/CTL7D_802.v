(* CTL7D_802.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 802) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_---1RD_1RE0LE_1LF1LE_1RA1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_---1LD_1LE0RE_1RF1RE_1LA1RD_1LA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LD0LB_0LE0RF_1RF0LE_0RA---_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0RD0RB_0RE0LF_1LF0RE_0LA---_1LE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_02 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RE0LD_0LE1LF_1RA0LC_1LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LE0RD_0RE1RF_1LA0RC_1RC0RF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_03 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RE0LD_1LB0LA_1LB1RF_0RC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LE0RD_1RB0RA_1RB1LF_0LC0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_04 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LD0LC_0LE1RC_0RF0LB_1RA---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RD0RC_0RE1LC_0LF0RB_1LA---_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LE1LD_0LC0RA_0RF0LA_---1RE_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RE1RD_0RC0LA_0LF0RA_---1LE_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA1LD_0LC0LE_1RF0LE_0RC---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA1RD_0RC0RE_1LF0RE_0LC---_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA1LD_0LE0LC_1LF0LD_1LG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA1RD_0RE0RC_1RF0RD_1RG---_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LC_0RE---_1LB1RF_1RA1LF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LD0RC_0LE---_1RB1LF_1LA1RF_1RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_09 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_1LB0LC_1RA0RF_0LC0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_1RB0RC_1LA0LF_0RC0LC_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_10 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_1LB1LB_---1RF_1RA0RF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_1RB1RB_---1LF_1LA0LF_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_1RC1LC_---1RF_1LD0LA_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_1LC1RC_---1LF_1RD0RA_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LD_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RD_0LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_15 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LD_1RE1LC_0RA1RF_---1RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RD1RD_1LE1RC_0LA1LF_---1LA_1RD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_16 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LD_1RE1LC_0RA1RF_---1RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RD1RD_1LE1RC_0LA1LF_---1LA_1RD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_17 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD1LB_---0LE_0LF0LE_1RF0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LD1RB_---0RE_0RF0RE_1LF0LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_18 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LD0LC_0LE0LD_1RF1RG_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RD0RC_0RE0RD_1LF1LG_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_19 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LE0RB_0RC0RF_0LF0LB_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RE0LB_0LC0LF_0RF0RB_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_20 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RB0LD_1RA0LE_1LD1LF_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LB0RD_1LA0RE_1RD1RF_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_21 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1RC_1LE0RA_1RG0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1LC_1RE0LA_1LG0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_22 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RF0RB_1LE0RB_0LB0LE_1RA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LF0LB_1RE0LB_0RB0RE_1LA0LC_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_802_23 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1RA0LF_0RD0RA_1RB1LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_---0RD_1LA0RF_0LD0LA_1LB1RG_0LC1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_802_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1RA0LF_0RB0RA_1LD1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1LA0RF_0LB0LA_1RD1LB_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
