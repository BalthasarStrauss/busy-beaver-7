(* CTL7D_6192.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6192) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_00 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RC1RD_1RA0LE_1RC1LD_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6192_01 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1LA_0RE0LF_1RC1RE_0LA0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1RA_0LE0RF_1LC1LE_0RA0RD_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LB1LA_0LD1RE_0RF0RE_1LD1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RB1RA_0RD1LE_0LF0LE_1RD1RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RG_1LA0LE_---0LF_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LG_1RA0RE_---0RF_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_0RE1LC_1LB---_1LG1LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF0RD_0LE1RC_1RB---_1RG1RD_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6192_05 : ~halts (TM_from_str "1RB0RA_1LC0LA_0LD0LB_0RE1LF_1RE0RA_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_0RD0RB_0LE1RF_1LE0LA_0RC1RG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_1LE1LC_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LA0RD_1RE1RC_1LB0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LE_1LF1RG_0LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RE_1RF1LG_0RC0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_08 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RG_1RF---_0RC0RE_1RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_09 : ~halts (TM_from_str "1RB0RA_1RC1LG_0RD---_0RE0RD_1RF0LF_1LF0RB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RG_0LD---_0LE0LD_1LF0RF_1RF0LB_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_10 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LC0LD_1LE0RA_0RF1LG_1RD1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0RC0RD_1RE0LA_0LF1RG_1LD1LF_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LG1RD_1RE1LD_---1RB_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0RG1LD_1LE1RD_---1LB_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RE0RD_1LC1LF_1LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LE0LD_1RC1RF_1RG0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_13 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LG1LD_1LA0RF_0LC0RB_---1LE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RG1RD_1RA0LF_0RC0LB_---1RE_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1LD_1LA0RA_1LB1RE_0LG1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RF1RD_1RA0LA_1RB1LE_0RG1RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_15 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_0RB0LE_1LF1LG_1RB1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_0LB0RE_1RF1RG_1LB1RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_16 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RG1LD_0RE1LB_1LF1RE_0RC1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LG1RD_0LE1RB_1RF1LE_0LC1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE1LA_0RB---_0RG0LE_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE1RA_0LB---_0LG0RE_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_18 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LG0LD_1LE---_1LA0LB_1LG0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RG0RD_1RE---_1RA0RB_1RG0LA_1RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_19 : ~halts (TM_from_str "1RB0RG_0RC---_0LD0LG_0RE0LC_1RF1RA_1LG1RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0RD0RG_0LE0RC_1LF1LA_1RG1LG_1LE1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_20 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1LD0LE_1LA0LD_0LG1RA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD---_1RD0RE_1RA0RD_0RG1LA_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_21 : ~halts (TM_from_str "1RB0RG_1LC---_0RA1LD_1RE0LE_1LE0LF_0LF1RC_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LA1RD_1LE0RE_1RE0RF_0RF1LC_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6192_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RA0LD_0RE0LF_0RC---_1LB0LG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LA0RD_0LE0RF_0LC---_1RB0RG_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0RE0LD_0LB0RB_1RA0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0LE0RD_0RB0LB_1LA0LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6192_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LG_1LE1LA_---0LF_0LF1RB_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1LD0RG_1RE1RA_---0RF_0RF1LB_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
