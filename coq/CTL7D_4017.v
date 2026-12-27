(* CTL7D_4017.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4017) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_00 : ~halts (TM_from_str "1RB1RC_0RC1RC_1LD0RD_0LA0LE_1RF1LG_1RB---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LC_1RD0LD_0RA0RE_1LF1RG_1LB---_1RD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_01 : ~halts (TM_from_str "1RB1RC_1LA1LA_0RG0RD_1LE1RA_1LF1LA_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RA_0LG0LD_1RE1LA_1RF1RA_1LG0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_02 : ~halts (TM_from_str "1RB1RC_1LA1LB_---1LD_1RF0LE_1LF0LC_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_---1RD_1LF0RE_1RF0RC_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_03 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RE0LD_---0RE_1LF0RA_0LG0RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1LE0RD_---0LE_1RF0LA_0RG0LB_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_04 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LF1LD_1LA0LD_0RF---_1RG1RF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1RF1RD_1RA0RD_0LF---_1LG1LF_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_05 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1RD_1RA0LE_0LF1LE_1LC1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1LD_1LA0RE_0RF1RE_1RC1RF_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_06 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LA1LE_1RF1LG_---0LA_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RA1RE_1LF1RG_---0RA_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_07 : ~halts (TM_from_str "1RB1RC_1LC0RC_1LD0RA_0RA1LE_1LF0LA_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1RD0LA_0LA1RE_1RF0RA_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1LE1LC_1LF1RE_1RA0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1RE1RC_1RF1LE_1LA0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LF0LD_1RE0LE_0RB0LG_0LD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RF0RD_1LE0RE_0LB0RG_0RD0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LC0LE_1LD0RA_1RE0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0RD_0RC0RE_1RD0LA_1LE0LG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_11 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0LE0LC_0RC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_0RE0RC_0LC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_12 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RA0LC_0RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LA0RC_0LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_14 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LD_1LE1LF_1RG1LA_0LE0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RD_1RE1RF_1LG1RA_0RE0RC_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_15 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_16 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD0RA_1LB0LA_1LB0LF_---1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD0LA_1RB0RA_1RB0RF_---1RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_17 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_18 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RG_1RF0LE_1RB0LD_0LG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LG_1LF0RE_1LB0RD_0RG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_19 : ~halts (TM_from_str "1RB1RC_1RC1RB_1RD0LF_1RE0RG_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1LD0RF_1LE0LG_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_20 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD1RG_---1LE_0RA0LF_1LE0LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD1LG_---1RE_0LA0RF_1RE0RE_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_21 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RD1LC_---1RE_1RA0LF_1RA1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1LD1RC_---1LE_1LA0RF_1LA1RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_22 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LD_1RE1LG_1LF1LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD0RD_1LE1RG_1RF1RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_23 : ~halts (TM_from_str "1RB1RD_0RC1RB_0RD0RC_1LE1LD_1LF---_1LG0LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_0LD0LC_1RE1RD_1RF---_1RG0RD_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4017_24 : ~halts (TM_from_str "1RB1RD_1LC0LB_1LD1LB_0RA1RE_1LF1RA_1RD1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1RD1RB_0LA1LE_1RF1LA_1LD1RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
