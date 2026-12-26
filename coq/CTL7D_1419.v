(* CTL7D_1419.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_00 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RG1LD_1LE1LC_1RA1LF_0LC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1LG1RD_1RE1RC_1LA1RF_0RC0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_01 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_0LE0LG_0RA1RB_0RC1RE_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_0RE0RG_0LA1LB_0LC1LE_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_02 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LB_1RA0LG_0RA0LD_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RB_1LA0RG_0LA0RD_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LB_1RA0LG_0RA1LD_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RB_1LA0RG_0LA1RD_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LG_1LA1LB_0LA0RA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RG_1RA1RB_0RA0LA_1RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_05 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LE0LC_0RA1RB_0RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LE1RD_0RE0RC_0LA1LB_0LG1LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RG1LD_1LE0LB_1RA0LC_0RA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LG1RD_1RE0RB_1LA0RC_0LA0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_07 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RG1LD_1LE0LB_1RA0LC_0RA1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LG1RD_1RE0RB_1LA0RC_0LA1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_08 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RG1LD_1LE0LB_1RA0LC_0RA1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LG1RD_1RE0RB_1LA0RC_0LA1RD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_09 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RG1LD_1LE0LC_1LA1LB_1LC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LG1RD_1RE0RC_1RA1RB_1RC0LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_10 : ~halts (TM_from_str "1RB1RB_1LC1RG_0LD0LD_1LE0RB_0LF1LB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0RD0RD_1RE0LB_0RF1RB_1LA---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_11 : ~halts (TM_from_str "1RB1RB_1LC1RG_0LD0LD_1LE0RB_1LF1LB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0RD0RD_1RE0LB_1RF1RB_1LA---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_12 : ~halts (TM_from_str "1RB1RB_1LC1RG_0LD0LD_1LE1RB_0LF1LB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0RD0RD_1RE1LB_0RF1RB_1LA---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_13 : ~halts (TM_from_str "1RB1RB_1LC1RG_0LD0LD_1LE1RB_1LF1LB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0RD0RD_1RE1LB_1RF1RB_1LA---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_14 : ~halts (TM_from_str "1RB1RB_1LC1RG_0LD0LD_1LE1RB_1LF1LB_1RD---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0RD0RD_1RE1LB_1RF1RB_1LD---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_15 : ~halts (TM_from_str "1RB1RB_1LC1RG_1LE1RD_---0RC_1LF0LF_1RB0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1RE1LD_---0LC_1RF0RF_1LB0RE_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_16 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RC0LD_1LE1RB_0LF1LB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LC0RD_1RE1LB_0RF1RB_1LA---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_17 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RC0LD_1LE1RB_1LF1LB_1RD---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LC0RD_1RE1LB_1RF1RB_1LD---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_18 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_19 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_20 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RE0LD_0LC1LC_0RC1RF_1LD0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LE0RD_0RC1RC_0LC1LF_1RD0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_21 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0LF_1LE1LD_1RF0LC_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0RF_1RE1RD_1LF0RC_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1419_22 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0RB_1LA1LE_1LG1LF_1LD0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0LB_1RA1RE_1RG1RF_1RD0RD_---1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_23 : ~halts (TM_from_str "1RB1RB_1RC0LA_1RD0RB_1LE1RF_1LF0LE_0LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1LD0LB_1RE1LF_1RF0RE_0RA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1419_24 : ~halts (TM_from_str "1RB1RB_1RC0LB_0LD1RG_1LE1LD_0LF1LA_0RB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RB_0RD1LG_1RE1RD_0RF1RA_0LB1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
