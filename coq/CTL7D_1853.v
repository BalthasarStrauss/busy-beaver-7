(* CTL7D_1853.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1853) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_00 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LF0LD_0LE0LC_1LC---_1RF0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RF0RD_0RE0RC_1RC---_1LF0LG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RA0LD_1LE0LC_0LF0LC_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LA0RD_1RE0RC_0RF0RC_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RA0LD_1LE0LC_1RA0LC_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LA0RD_1RE0RC_1LA0RC_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RC1LD_0LE0LC_1RE1LF_1RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LC1RD_0RE0RC_1LE1RF_1LG1LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1LA1RE_---0RF_0RG1RA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1RA1LE_---0LF_0LG1LA_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RB1RE_---0RA_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LB1LE_---0LA_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1LD_0LE0LC_1RE1RF_1RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD1RD_0RE0RC_1LE1LF_1LG1LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_0RE0LA_1RG0RA_0RE1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_0LE0RA_1LG0LA_0LE1RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_0RE1RE_0RG1RF_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_0LE1LE_0LG1LF_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_1LE---_0RA1RF_0LG1RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_1RE---_0LA1LF_0RG1LG_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LD_0RE0LC_1RA1RD_1RG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RD_0LE0RC_1LA1LD_1LG1LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE0LD_1LB0LE_1LF0LD_0RA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE0RD_1RB0RE_1RF0RD_0LA1RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB1LG_0RF1LG_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB1RG_0LF1RG_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE1LD_0LB1LG_0RF1RC_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE1RD_0RB1RG_0LF1LC_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_0LE0LE_1LB0LG_0LG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_0RE0RE_1RB0RG_0RG1LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_15 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_0LE0RC_1LB0LG_0LD1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_0RE0LC_1RB0RG_0RD1LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_16 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_0LE0RC_1LB0LG_0LD1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_0RE0LC_1RB0RG_0RD1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_17 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_0LE0RC_1LB0LG_1LF1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_0RE0LC_1RB0RG_1RF1LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_18 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_1RC0LE_1LB0LG_1LF1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_1LC0RE_1RB0RG_1RF1LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_19 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_1RE0LG_---0RA_1RA0RD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_1LE0RG_---0LA_1LA0LD_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_20 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RB0LD_0LE0LC_1RE0RA_---1RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LB0RD_0RE0RC_1LE0LA_---1LG_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_21 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD1LA_---0RE_0LB0RA_0RG0LB_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD1RA_---0LE_0RB0LA_0LG0RB_0RE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_22 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD1LA_---0RE_0RA0RA_0RG0LB_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD1RA_---0LE_0LA0LA_0LG0RB_1RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_23 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD1LA_---0RE_0RD0RA_0RG0LB_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD1RA_---0LE_0LD0LA_0LG0RB_0RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1853_24 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB1RG_---1RA_1LB0RD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB1LG_---1LA_1RB0LD_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
