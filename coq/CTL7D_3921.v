(* CTL7D_3921.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3921) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE1LF_1RB1RC_---0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE1RF_1LB1LC_---0RG_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_01 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_02 : ~halts (TM_from_str "1RB1LA_1LC1LG_1RE0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1LE0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1LD_1RE1LG_---0RF_0LA1RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1RD_1LE1RG_---0LF_0RA1LA_0RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_04 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD0LC_0RE0LB_---0RF_0RA1RD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_1RD0RC_0LE0RB_---0LF_0LA1LD_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_05 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RE_0LA1LD_1RF0RB_---1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LE_0RA1RD_1LF0LB_---1LG_1LA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_06 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RG_1RE1LD_---0RF_1RB0LB_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1LG_1LE1RD_---0LF_1LB0RB_0LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD1RF_1RE0RB_1LA1LB_0RG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD1LF_1LE0LB_1RA1RB_0LG---_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_08 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LC0RD_1LE---_1LF0LF_0LG0LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RC0LD_1RE---_1RF0RF_0RG0RE_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LC_0RF1LE_1LC0LD_1LE1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0RC_0LF1RE_1RC0RD_1RE1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_10 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1RE0LF_1LD1RB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0LG_1LE0RF_1RD1LB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_11 : ~halts (TM_from_str "1RB1LB_0LC---_1RD0LC_1RE1LD_1RF0RD_1LG0RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_1LD0RC_1LE1RD_1LF0LD_1RG0LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_12 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0LD_1RE0RG_1RF0RC_1LB0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LE0RD_1LE0LG_1LF0LC_1RB0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3921_13 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RF1LD_1RE1LA_---1RF_1RG1RE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LF1RD_1LE1RA_---1LF_1LG1LE_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_14 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LA_1LE0LE_0LF0LD_0LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RA_1RE0RE_0RF0RD_0RG0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_15 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LD0RG_1LE---_0LF1LF_0LG0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RB_1RD0LG_1RE---_0RF1RF_0RG0RD_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_16 : ~halts (TM_from_str "1RB1LB_1LC---_0LG1LD_1RE0RF_1LA0RD_0RG0LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RG1RD_1LE0LF_1RA0LD_0LG0RB_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3921_17 : ~halts (TM_from_str "1RB1LB_1LC0LA_0RD1LB_---0RE_1RG1LF_1RD0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0LD1RB_---0LE_1LG1RF_1LD0RE_0RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_18 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1LA1RE_1RE1RF_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1RA1LE_1LE1LF_0LC0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_19 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1LA1RE_1RE1RF_0RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1RA1LE_1LE1LF_0LC1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_20 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RD0LB_1RF0RE_1RA---_1RG0LC_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1LD0RB_1LF0LE_1LA---_1LG0RC_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_21 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RE0LD_0LB0LF_1RA0RC_1LD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LE0RD_0RB0RF_1LA0LC_1RD1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF0LD_0RE0LC_0LB0LD_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LF0RD_0LE0RC_0RB0RD_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0LB_1RE1RG_1RF0LB_1LA1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0RB_1LE1LG_1LF0RB_1RA1LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3921_24 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA---_1LB0LB_1RC0RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA---_1RB0RB_1LC0LG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
