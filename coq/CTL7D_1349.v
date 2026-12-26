(* CTL7D_1349.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1349) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_00 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LF0LD_1RE1LC_1RA1LG_0RE0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RF0RD_1LE1RC_1LA1RG_0LE0RB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_01 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RA0LD_1RE0RF_1RD0RA_1LG0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0LA0RD_1LE0LF_1LD0LA_1RG0RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_02 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RD1LB_---1RA_1LB0RF_1RG0RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0LD1RB_---1LA_1RB0LF_1LG0LC_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_03 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RD1LB_---1RA_1LB0RF_1RG0RC_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0LD1RB_---1LA_1RB0LF_1LG0LC_1LE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_04 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD0LD_1RE0RF_1LA1LG_0LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD0RD_1LE0LF_1RA1RG_0RB0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_05 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RD1LB_0RF0RA_0LF1LD_1RG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LD1RB_0LF0LA_0RF1RD_1LG0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_06 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LA1LD_1LE0LD_0RA0LB_1LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RA1RD_1RE0RD_0LA0RB_1RG0LA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_07 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LD0LB_1RE0LC_0RA0RA_0LG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RD0RB_1LE0RC_0LA0LA_0RG0LD_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_08 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1RA0RE_0RF0LB_1RA0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1LA0LE_0LF0RB_1LA0RG_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_09 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_---1LA_1LB0RD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_---1RA_1RB0LD_1LF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_10 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_---1LA_1LB0RD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_---1RA_1RB0LD_1LF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_11 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_---1RA_1LB0RD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_---1LA_1RB0LD_1LF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_12 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RD1LB_1RG1RE_---1RA_1LB0RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0LD1RB_1LG1LE_---1LA_1RB0LD_1LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_13 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LD1LC_0RE0LA_0RA1RE_1RG0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1RD1RC_0LE0RA_0LA1LE_1LG0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_14 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RA0LD_0LE0LG_0LF---_0RF0RC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LA0RD_0RE0RG_0RF---_0LF0LC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_15 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RA0LD_0LE0LG_0RF---_0RF0RC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LA0RD_0RE0RG_0LF---_0LF0LC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_16 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RA0LD_0RE0LG_0RF0LA_---0RC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LA0RD_0LE0RG_0LF0RA_---0LC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_17 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RA0LD_1LE0LG_0RB---_0RF0RC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LA0RD_1RE0RG_0LB---_0LF0LC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_18 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RA0RD_1LE1RE_1LB0RG_0RD0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LA0LD_1RE1LE_1RB0LG_0LD0RB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_19 : ~halts (TM_from_str "1RB1RA_1LC0LG_---1LD_1LE0LD_1LF1LB_1RG0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---1RD_1RE0RD_1RF1RB_1LG0RE_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_20 : ~halts (TM_from_str "1RB1RA_1LC0LG_---1LD_1LE0LD_1LF1LB_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---1RD_1RE0RD_1RF1RB_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_21 : ~halts (TM_from_str "1RB1RA_1LC0LG_---1LD_1LE1LB_0LF0LE_1RF0RA_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---1RD_1RE1RB_0RF0RE_1LF0LA_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_22 : ~halts (TM_from_str "1RB1RA_1LC0LG_---1LD_1LE1LB_0LF0LE_1RF0RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---1RD_1RE1RB_0RF0RE_1LF0LA_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_23 : ~halts (TM_from_str "1RB1RA_1LC0LG_---1LD_1LE1LB_1RF1LE_1LA0RE_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---1RD_1RE1RB_1LF1RE_1RA0LE_0RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1349_24 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LD0LC_0RE0LB_1RF1LF_0RA0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0RD0RC_0LE0RB_1LF1RF_0LA0LD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
