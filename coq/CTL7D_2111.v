(* CTL7D_2111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LD_0RE0LC_0RA1LB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RD1RD_0LE0RC_0LA1RB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE1LG_1RF1LF_0RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE1RG_1LF1RF_0LA0RB_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA1LF_0LD0LA_0RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA1RF_0RD0RA_0LA0LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1LD_1LE---_1LF1RE_0LC0RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA1RD_1RE---_1RF1LE_0RC0LB_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_04 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LD1LB_1RE1RG_0RG1LF_---0LD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RC_1RD1RB_1LE1LG_0LG1RF_---0RD_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_05 : ~halts (TM_from_str "1RB0LE_1LC1LD_---1LA_1LE0LD_1RF1LC_0LG0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_---1RA_1RE0RD_1LF1RC_0RG0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_06 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD1LB_1LB1RA_---0RC_0LB1LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1LD1RB_1RB1LA_---0LC_0RB1RG_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_07 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RG0RD_---1RE_1LF0RA_1LG1LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LG0LD_---1LE_1RF0LA_1RG1RE_1RA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_0RB1RA_1RF1LE_1RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RC1RA_0LB1LA_1LF1RE_1LG0RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RD1RC_1LA0RG_0RF0LA_0LB---_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LD1LC_1RA0LG_0LF0RA_0RB---_1LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_10 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_11 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RG_1RE1LA_1LF0LD_0LA1LF_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LG_1LE1RA_1RF0RD_0RA1RF_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_12 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RG_1LE1RF_1LA0RD_1RE0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD0LG_1RE1LF_1RA0LD_1LE0LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RF_1LA0LA_1RC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LF_1RA0RA_1LC0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1RE0RE_1LA0LF_1LB1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1LE0LE_1RA0RF_1RB1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_15 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LE_0LA0LC_0LC0RF_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0RE_0RA0RC_0RC0LF_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_16 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_1LD0LA_0LG1RD_1RA0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_1RD0RA_0RG1LD_1LA0RA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RG0LA_1LA0LA_1RB---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_0LG0RA_1RA0RA_1LB---_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RG_1LA0LA_1RB---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LG_1RA0RA_1LB---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2111_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RC_1LE1RB_0LA0LF_1LD1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1LC_1RE1LB_0RA0RF_1RD1RE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_20 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE0RF_1LA0LB_0RG0RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD---_1RE0LF_1RA0RB_0LG0LA_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_21 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD1RD_1RG0RA_1RF0LA_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1RD1LD_1LG0LA_1LF0RA_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LC_1LE0LD_1RF0RB_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RC_1RE0RD_1LF0LB_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_23 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE1RG_1LF0LF_1RC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE1LG_1RF0RF_1LC0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2111_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LG_0RE1LA_0LF1RC_0RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0RG_0LE1RA_0RF1LC_0LA1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
