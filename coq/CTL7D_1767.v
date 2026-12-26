(* CTL7D_1767.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1767) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_00 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RG_1LE0LA_0RB---_0LF1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0LG_1RE0RA_0LB---_0RF1RD_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_01 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LG_1LE0RA_1RF0LC_0LD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RG_1RE0LA_1LF0RC_0RD1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_02 : ~halts (TM_from_str "1RB1LD_0LC---_0RF1LD_1LE0LG_1RF0LA_0LB1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LF1RD_1RE0RG_1LF0RA_0RB1LG_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_03 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_04 : ~halts (TM_from_str "1RB1LD_0LC0LA_0RA1LC_1RE0LG_0RF1RD_1LB1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RA_0LA1RC_1LE0RG_0LF1LD_1RB1LB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_05 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_1LA0LE_0LG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_1RA0RE_0RG0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_06 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_1LB1LE_1LF0LA_---1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_1RB1RE_1RF0RA_---1LG_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_07 : ~halts (TM_from_str "1RB1LD_0LC0RC_1RG1RD_1LE1RE_1RA1LF_1LA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1LG1LD_1RE1LE_1LA1RF_1RA0RE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LG_1LG0LF_1LA---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RG_1RG0RF_1RA---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_09 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0LE_1RE1LA_0RB0LF_---1LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0RE_1LE1RA_0LB0RF_---1RG_1LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1767_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD0RA_0LB0LF_1LD0RC_0LB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD0LA_0RB0RF_1RD0LC_0RB1RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_1RD0LF_1LE1RG_1RB1LA_0RA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RF_1LD0RF_1RE1LG_1LB1RA_0LA0RE_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0LG_1LE1LA_1LF1LC_0LA---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0RG_1RE1RA_1RF1RC_0RA---_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1767_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD0LC_1LE1RC_1LG0LF_0LA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD0RC_1RE1LC_1RG0RF_0RA0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_14 : ~halts (TM_from_str "1RB1LD_1LB0LC_0LD0LB_1RE1LF_1RE0RF_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_0RD0RB_1LE1RF_1LE0LF_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_15 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LG1LE_1LA0RF_1LF1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RG1RE_1RA0LF_1RF1LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1767_16 : ~halts (TM_from_str "1RB1LD_1LC0LB_1LD1LB_1RA0RE_1RF1RD_1RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1RD1RB_1LA0LE_1LF1LD_1LD1LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_17 : ~halts (TM_from_str "1RB1LD_1LC0LE_---1RD_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_---1LD_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_18 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LF1LD_1RD1RE_0LC0RB_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1RF1RD_1LD1LE_0RC0LB_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_19 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG0RA_1RE0LE_0RB1LF_---0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RG0LA_1LE0RE_0LB1RF_---0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1767_20 : ~halts (TM_from_str "1RB1LD_1LC1LB_---1LD_1RE1LG_1RA1RF_0RB0RD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---1RD_1LE1RG_1LA1LF_0LB0LD_0LA0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_21 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LE0RD_0RC1RC_1LG0LF_0LG---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RE0LD_0LC1LC_1RG0RF_0RG---_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_22 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LF0LG_1RD0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RF0RG_1LD0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_23 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_1LC1LE_0RE0LA_0RG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA1LC_1RC1RE_0LE0RA_0LG0LB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1767_24 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RG_0RF0LE_0LD1LA_0RA1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA0LG_0LF0RE_0RD1RA_0LA1RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
