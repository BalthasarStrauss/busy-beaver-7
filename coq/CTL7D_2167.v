(* CTL7D_2167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2167_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0RD_1LE1RB_0LF0LG_0LC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0LD_1RE1LB_0RF0RG_0RC1RD_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RE_1LA0LD_1LE0RF_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LE_1RA0RD_1RE0LF_1LG1LC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LD_1LA1LD_0RG1RF_1RC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RD_1RA1RD_0LG1LF_1LC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LF_1LA1LE_0LG1LC_1RD1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RF_1RA1RE_0RG1RC_1LD1LB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LC0RD_---1LE_0LF1RG_1RF0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RC0LD_---1RE_0RF1LG_1LF0RE_0LA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_05 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0LG_1RE1LE_1LF0RF_0RA1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0RG_1LE1RE_1RF0LF_0LA1RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LC_1RE0LC_1LE1RF_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RC_1LE0RC_1RE1LF_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LF_1LA1LD_1RG1RA_1LF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RF_1RA1RD_1LG1LA_1RF0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_1LB0LE_1LC1LA_0RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1LF_1RB0RE_1RC1RA_0LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_1LB0LE_1LC1LA_0RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1LF_1RB0RE_1RC1RA_0LG1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RE1LD_0RF1RE_1LG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RC_1LE1RD_0LF1LE_1RG1LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LE_1LB---_1LA1LE_0RA0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0LD0RE_1RB---_1RA1RE_0LA0LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LA_---1LE_0LA1RB_0RB1RG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0RA_---1RE_0RA1LB_0LB1LG_1RE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_13 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD0RE_1RC1LA_0RF1RB_0LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD0LE_1LC1RA_0LF1LB_0RG0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_14 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_15 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1LD_1RE0LE_0RF1LA_1LC1RE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LG1RD_1LE0RE_0LF1RA_1RC1LE_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_16 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD1RC_0RE0LF_1LA0RB_1LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_1LD1LC_0LE0RF_1RA0LB_1RG0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_17 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RG1LD_0LE1LA_0LF---_1RC1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RG_0LG1RD_0RE1RA_0RF---_1LC1RF_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_18 : ~halts (TM_from_str "1RB0LD_0LC1RD_1RF1LA_0RE0LG_1LB0LF_0RA---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1LF1RA_0LE0RG_1RB0RF_0LA---_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_19 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LA1LD_0LA0RE_1LD1RF_1RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RA1RD_0RA0LE_1RD1LF_1LG---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_20 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0LA_1LE0LG_0RB1LA_1RE0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0RA_1RE0RG_0LB1RA_1LE0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LF_0LA1LE_0LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RF_0RA1RE_0RG0RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_22 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LB1RD_1RE0LG_1LF0LB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RB1LD_1LE0RG_1RF0RB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_23 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LB1RD_1RE1LG_1LF0LB_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RB1LD_1LE1RG_1RF0RB_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2167_24 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD0RF_1LE0LA_1LB1RF_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD0LF_1RE0RA_1RB1LF_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
