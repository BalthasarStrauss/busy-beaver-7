(* CTL7D_7000.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7000) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_00 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RB0LA_0RF0LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LB0RA_0LF0RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7000_01 : ~halts (TM_from_str "1RB1RD_0RC1RE_0RD0RA_0LE1RG_1LE0LF_1LC1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LE_0LD0LA_0RE1LG_1RE0RF_1RC1RE_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_02 : ~halts (TM_from_str "1RB1RD_1LC0LC_0LF1RA_1LD0RE_---0RF_0RG0LC_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0RF1LA_1RD0LE_---0LF_0LG0RC_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_03 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RF1RA_1LE0RB_1LE1LA_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LF1LA_1RE0LB_1RE1RA_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_04 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1LA_1LC0RE_---0RF_0RC0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1RA_1RC0LE_---0LF_0LC0RG_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_05 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LE0RE_0RG0RF_0RC0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RE0LE_0LG0LF_0LC0RD_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_06 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_1LG0RE_---0RF_0RC0LD_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_1RG0LE_---0LF_0LC0RD_0LG0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7000_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RF_1LB1LE_0LB0RA_1RG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LF_1RB1RE_0RB0LA_1LG0RA_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_08 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LA1LD_1LA0LC_1LC0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RA1RD_1RA0RC_1RC0LF_1LA---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_09 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_1RE1LB_1LF1RD_1LB0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_1LE1RB_1RF1LD_1RB0RF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LA_0LE0LF_1LF1LD_0LA---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RA_0RE0RF_1RF1RD_0RA---_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7000_11 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RF0LD_0LE1LC_0RC1RC_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LF0RD_0RE1RC_0LC1LC_1LA0LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7000_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RA0LD_1RE1LD_1RF0LC_0RB0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LA0RD_1LE1RD_1LF0RC_0LB0LF_1LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_13 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LC0RD_---0RE_0RF0LF_1LF1LG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RC0LD_---0LE_0LF0RF_1RF1RG_1LB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7000_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LC1RD_---0RE_0LF0RG_1LG0LE_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RC1LD_---0LE_0RF0LG_1RG0RE_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
