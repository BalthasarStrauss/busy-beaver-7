(* CTL7D_636.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 636) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LF_0LA1LE_0LC0RF_0RF1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1RF_0RA1RE_0RC0LF_0LF1LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LF_0LA1LE_0LC0RF_1RD1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1RF_0RA1RE_0RC0LF_1LD1LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_1LD1LE_1RA0LF_0LE1RC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LG_1RD1RE_1LA0RF_0RE1LC_1LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_03 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LA_1LE1RA_0LF1LF_1LG1LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RA_1RE1LA_0RF1RF_1RG1RE_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_04 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LD_1RE1LA_1LF0LG_0LC1LF_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RD_1LE1RA_1RF0RG_0RC1RF_0LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_05 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_1LE0LF_1RA0LD_0LG0LD_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RF_1RE0RF_1LA0RD_0RG0RD_0RC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_06 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_1LE0LF_1RA0LD_0LG1LG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RF_1RE0RF_1LA0RD_0RG1RG_0LE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_07 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RA_1LE1RG_0LF0LE_1RF1LD_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LA_1RE1LG_0RF0RE_1LF1RD_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_08 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1LE_1LE0LF_1RA0LD_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1RE_1RE0RF_1LA0RD_1RG1RD_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_09 : ~halts (TM_from_str "1RB0RE_0RC0LA_1RD0LG_0LE1RB_1RA1RF_1RG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1LD0RG_0RE1LB_1LA1LF_1LG---_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_10 : ~halts (TM_from_str "1RB0RE_0RC0LA_1RD0LG_1LE1RB_1RA1RF_---1RG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1LD0RG_1RE1LB_1LA1LF_---1LG_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_11 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LA_1LE1LF_1RG0LF_1LC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RA_1RE1RF_1LG0RF_1RC0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_12 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LE_1LE0LF_1RA0LD_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1RE_1RE0RF_1LA0RD_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_13 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LA1LD_1RA0LB_1RA0LF_1LG---_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RA1RD_1LA0RB_1LA0RF_1RG---_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_14 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_1LA0RG_0RD0LF_1LE0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RD1LA_1RA0LG_0LD0RF_1RE0RD_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_15 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LG_1LE0LC_1RF0LD_0LA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RG_1RE0RC_1LF0RD_0RA0LB_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_16 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LE_1LE0LF_1RA0LD_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RE_1RE0RF_1LA0RD_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_17 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RA1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_18 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RE_1LB0LA_1RF0RD_0LD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LE_1RB0RA_1LF0LD_0RD0LG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_19 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RE_1LB0LA_1RF0RD_0LD1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LE_1RB0RA_1LF0LD_0RD1LG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_20 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD0RA_1LE0LB_1LG1LF_0LA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD0LA_1RE0RB_1RG1RF_0RA0RD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_21 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RA_1LE1RG_1LB0LF_1LB1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD1LA_1RE1LG_1RB0RF_1RB1RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_22 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1LB1LF_0LF0RG_0LD1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_1LD1LA_1RB1RF_0RF0LG_0RD1RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_23 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0LE_1RA1LC_1LF1RA_1LG0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0RE_1LA1RC_1RF1LA_1RG0RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_636_24 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RB_0LE1LA_1RC0LD_1LE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LB_0RE1RA_1LC0RD_1RE1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
