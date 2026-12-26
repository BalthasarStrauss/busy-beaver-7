(* CTL7D_2143.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2143) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RA0LC_0RF0RD_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LA0RC_0LF0LD_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_01 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RA0LC_0RF0RF_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LA0RC_0LF0LF_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_02 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RA0LC_1RF0RD_0LE0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LA0RC_1LF0LD_0RE0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RC0LC_1LB0RF_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LC0RC_1RB0LF_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2143_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_1RE---_0RF0LF_1RA0LB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RC_1LE---_0LF0RF_1LA0RB_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_05 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0LA_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0RA_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_06 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0RC_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0LC_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_07 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0RC_1LD1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0LC_1RD1RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_08 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0RC_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0LC_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_09 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_0LC0LF_1RA0RC_1RF1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_0RC0RF_1LA0LC_1LF1RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_1LB1RF_0RF0LE_0RA1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_1RB1LF_0LF0RE_0LA1LD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_1LB1RF_0RF0LE_0RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_1RB1LF_0LF0RE_0LA1LD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0LD_1RE0LE_0RB1LG_---0LA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF0RD_1LE0RE_0LB1RG_---0RA_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF1LD_0RE0LC_0RB0LF_1LC0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF1RD_0LE0RC_0LB0RF_1RC0LA_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_15 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF1LD_1LA1LC_---0RF_1LC1RA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF1RD_1RA1RC_---0LF_1RC1LA_0LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_16 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RG0LD_1LA1LC_1LF---_0LA0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LG0RD_1RA1RC_1RF---_0RA0LA_1RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RG0LD_1LA1LC_1LF---_1LD0RA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LG0RD_1RA1RC_1RF---_1RD0LA_0RG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_18 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RG0LD_1RA1LF_0RF0RE_0LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LG0RD_1LA1RF_0LF0LE_0RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_0LE0LD_1LF1LE_1RA0LC_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_0RE0RD_1RF1RE_1LA0RC_0LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2143_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_0RE0LA_0RB1RD_1RB0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_0LE0RA_0LB1LD_1LB0RG_1RD1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2143_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_1LE0LC_1LF1LG_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_1RE0RC_1RF1RG_1LG0RE_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_1LE1RG_0LF0LB_1RA0LB_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_1RE1LG_0RF0RB_1LA0RB_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_23 : ~halts (TM_from_str "1RB1RG_1LC1RF_---1LD_1LE0LC_1RB0LA_0RA0RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---1RD_1RE0RC_1LB0RA_0LA0LG_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2143_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LC0LD_0RE0LA_1RF---_1RA0RE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RC0RD_0LE0RA_1LF---_1LA0LE_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
