(* CTL7D_622.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 622) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE1RA_0RC1LE_1RC1RF_1LB0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RE1LA_0LC1RE_1LC1LF_1RB0RD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RE1LD_1RA0LE_1LF1LE_1LD0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0LE1RD_1LA0RE_1RF1RE_1RD0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_1RE0RF_1LG0RB_---0LE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_1LE0LF_1RG0LB_---0RE_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE0LD_1LC0RE_1RA0LF_1LD---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE0RD_1RC0LE_1LA0RF_1RD---_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE0LD_1LC0RE_1RA0LF_1LD0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE0RD_1RC0LE_1LA0RF_1RD0LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA0LB_1RE1LC_0LB1RF_0RC0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LA0RB_1LE1RC_0RB1LF_0LC0RA_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_622_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA0LB_1RE1LC_1LF1RF_0RC0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LA0RB_1LE1RC_1RF1LF_0LC0RA_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_07 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA1LB_0RC0RE_1RD0LF_1LE0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LA1RB_0LC0LE_1LD0RF_1RE0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD1LD_1LE0LD_0RE0LF_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LD1RD_1RE0RD_0LE0RF_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD1RC_1LE1LD_0RF1LF_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LD1LC_1RE1RD_0LF1RF_1LA0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LB1LC_0LE0RF_1RA0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LE0RD_1RB1RC_0RE0LF_1LA0LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LB1LC_0RB0RF_1RA0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LE0RD_1RB1RC_0LB0LF_1LA0LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_12 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0LD_1RE1LD_0RF1RA_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RA0RD_1LE1RD_0LF1LA_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_622_13 : ~halts (TM_from_str "1RB0RD_1RC---_0LA1RF_1RE1RG_1LF1LG_0RC0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RA1LF_1LE1LG_1RF1RG_0LC0RE_0RF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_14 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1LC_1RF1LE_0LC1LF_1RG0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RD1RC_1LF1RE_0RC1RF_1LG0RD_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_15 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RA_1LF1LE_0RF1LC_1RG0LD_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RD1LA_1RF1RE_0LF1RC_1LG0RD_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_16 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0LG_0RE1RA_1RF0LA_1LG0LF_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD0RG_0LE1LA_1LF0RA_1RG0RF_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_17 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_0RE1RD_1LF0LG_1LG0LF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LA_0LE1LD_1RF0RG_1RG0RF_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_18 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LE_1RA1RE_0LF1LC_0LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD0RE_1LA1LE_0RF1RC_0RA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_622_19 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_0RF0LE_0LC1LE_0LA1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD0LF_0LF0RE_0RC1RE_0RA1LG_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_20 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_1LE1RD_0LF0LE_1LG0RA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD0LF_1RE1LD_0RF0RE_1RG0LA_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_21 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1LF_0LE1LD_1RF0LF_1RG1LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1RF_0RE1RD_1LF0RF_1LG1RA_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_22 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_0LE0LD_0RF1LE_1RG1LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_0RE0RD_0LF1RE_1LG1RC_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_23 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_0RE0LE_0LF0LD_1RG1LF_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_0LE0RE_0RF0RD_1LG1RF_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_622_24 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1LG0RE_0RC1LF_1LE1LF_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1RG0LE_0LC1RF_1RE1RF_0RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
