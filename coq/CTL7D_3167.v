(* CTL7D_3167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_00 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RD_1RC0RF_1RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE0LD_1LC0LF_1LD1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_01 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD0LB_0RG1RE_1LA0RF_0LD1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD0RB_0LG1LE_1RA0LF_0RD1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_02 : ~halts (TM_from_str "1RB1LD_1LC0LG_---1RA_0RC1RE_0RC1RF_1LB1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---1LA_0LC1LE_0LC1LF_1RB1LD_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LD_0LE1LC_1RA1LC_1RG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RD_0RE1RC_1LA1RC_1LG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1LC1LE_1LF0LA_1LA1RF_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1LA_1RC1RE_1RF0RA_1RA1LF_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LC1RD_1LA1LE_1LA0LF_1RG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RC1LD_1RA1RE_1RA0RF_1LG---_0LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_06 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LA0RD_0LE1LD_1RF0LF_0RC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1RA0LD_0RE1RD_1LF0RF_0LC0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_07 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RD0LD_0LE1RG_1LF0RD_1LA---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LD0RD_0RE1LG_1RF0LD_1RA---_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_08 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LB1RD_1LA0LA_1LE0RF_---1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1RB1LD_1RA0RA_1RE0LF_---1LG_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_09 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RE1LD_0LB0RA_1RG0RC_0LD0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_1LE1RD_0RB0LA_1LG0LC_0RD0RC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_0RE1LF_1LA1RE_1LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_0LE1RF_1RA1LE_1RG0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0RA_1RE1LD_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0LA_1LE1RD_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_12 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_0RF0LA_0LE0RF_1RG0LA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_0LF0RA_0RE0LF_1LG0RA_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_13 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1LG1LE_1LA0RF_1LF1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1RG1RE_1RA0LF_1RF1LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_14 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA---_1RE0LB_1LD1RF_0RG0LG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA---_1LE0RB_1RD1LF_0LG0RG_0LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_15 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RA_1RF0LE_---0RD_1LA0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LA_1LF0RE_---0LD_1RA0RG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1LC_0LA1LF_0LG---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0LE1RC_0RA1RF_0RG---_0RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_17 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD1RF_0LA1LE_0LD1RB_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RD1LF_0RA1RE_0RD1LB_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_18 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RB_1LE0RD_0LF0LD_1LB0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LB_1RE0LD_0RF0RD_1RB0RG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_19 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0LG_1LA1LE_0LF1LC_1LD1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0RG_1RA1RE_0RF1RC_1RD1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_20 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_1LA1LE_1LF0LA_1RB0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_1RA1RE_1RF0RA_1LB0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_21 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0LB_1RD0LF_0RD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0RB_1LD0RF_0LD0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_22 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_23 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_1LF0LA_1LC---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_1RF0RA_1RC---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3167_24 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_0LE0LD_1RF0RB_1RE1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD0LB_0RE0RD_1LF0LB_1LE1RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
