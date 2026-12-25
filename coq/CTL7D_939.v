(* CTL7D_939.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 939) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_939_00 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RE_0RE1LG_1RC0LF_1LE0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LE_0LE1RG_1LC0RF_1RE0LB_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RE_1LE1LG_1RC0LF_1LE0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LE_1RE1RG_1LC0RF_1RE0LB_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_02 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LA_1RE0LC_1RF0RD_0RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD0RA_1LE0RC_1LF0LD_0LA1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_03 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LA_1RE0LC_1RF0RD_1LD1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD0RA_1LE0RC_1LF0LD_1RD1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD1LA_1RE0LA_1RB0RF_0RA1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD1RA_1LE0RA_1LB0LF_0LA1LD_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_05 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD1LA_1RE0LD_1RB1LF_1RC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD1RA_1LE0RD_1LB1RF_1LC1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_939_06 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1LE_0RF0RE_0LC1LA_1LB0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD1RE_0LF0LE_0RC1RA_1RB0RC_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_07 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD1LB_0RF0RE_---0RC_1RB1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD1RB_0LF0LE_---0LC_1LB1LG_0LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_939_08 : ~halts (TM_from_str "1RB1LC_0LB1RC_0RD0LG_0RE1RA_1LF0RF_1LA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_0LD0RG_0LE1LA_1RF0LF_1RA---_0RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_09 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1LD_1RE0LA_1RG0RF_0RG1LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0RA1RD_1LE0RA_1LG0LF_0LG1RE_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_10 : ~halts (TM_from_str "1RB1LC_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_11 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC0RG_1LF0LF_1RD0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC0LG_1RF0RF_1LD0RE_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_12 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC0RG_1LF0LF_1RD0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC0LG_1RF0RF_1LD0RE_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_13 : ~halts (TM_from_str "1RB1LC_0LC0LB_1LE0LD_1LA0RF_0LF0LB_0RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RB_1RE0RD_1RA0LF_0RF0RB_0LG0RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_14 : ~halts (TM_from_str "1RB1LC_0LC0LB_1RF0RD_1RE0LE_1LD0LA_0RG1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RB_1LF0LD_1LE0RE_1RD0RA_0LG1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_15 : ~halts (TM_from_str "1RB1LC_0LC0LD_0RD1LA_1RE1LB_1RA0RF_0RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_0LD1RA_1LE1RB_1LA0LF_0LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_16 : ~halts (TM_from_str "1RB1LC_0LC0RA_0LE1LD_1LA0LF_---1RA_1LG0RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LA_0RE1RD_1RA0RF_---1LA_1RG0LF_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_17 : ~halts (TM_from_str "1RB1LC_0LC0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_18 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LE_0LA1RF_0RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RE_0RA1LF_0LG0LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_939_19 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1RC_0LA1RF_0RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1LC_0RA1LF_0LG0RB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_20 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LD1LC_1RE0LE_1RF1LG_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RD1RC_1LE0RE_1LF1RG_1RA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_21 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LF1LA_1RE0RG_0RB---_0LG0LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RF1RA_1LE0LG_0LB---_0RG0RF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_939_22 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LF1LA_1RE1RF_0RF0RG_1RA0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RF1RA_1LE1LF_0LF0LG_1LA0RB_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_23 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA0LD_1LC1LE_1LF0RC_---0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA0RD_1RC1RE_1RF0LC_---0LG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_939_24 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA0LD_1LC1LE_1LF0RC_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA0RD_1RC1RE_1RF0LC_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
