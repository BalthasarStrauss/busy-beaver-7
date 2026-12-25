(* CTL7D_835.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 835) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_00 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RF1RD_0LE0LG_1LC0LF_1LE0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB0LC_1LF1LD_0RE0RG_1RC0RF_1RE0LA_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_01 : ~halts (TM_from_str "1RB1LA_1LC0LB_0LA1RD_---1RE_0RB0RF_1LB1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0RA1LD_---1LE_0LB0LF_1RB1LG_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_02 : ~halts (TM_from_str "1RB1LA_1LC0LB_0LA1RD_---1RE_0RB0RF_1LB1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0RA1LD_---1LE_0LB0LF_1RB1LG_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_03 : ~halts (TM_from_str "1RB1LA_1LC0LB_0LA1RD_---1RE_1LF0RF_1LB1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0RA1LD_---1LE_1RF0LF_1RB1LG_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_04 : ~halts (TM_from_str "1RB1LA_1LC0LB_0RD0LB_1RE1RC_1RF---_1RA1RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0LD0RB_1LE1LC_1LF---_1LA1LG_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_05 : ~halts (TM_from_str "1RB1LA_1LC0LB_0RD0LC_1LB1RE_1RF1LA_1RG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_0LD0RC_1RB1LE_1LF1RA_1LG---_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_06 : ~halts (TM_from_str "1RB1LA_1LC0LB_1LG1RD_0RE0LD_0RF---_1RC0RC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_1RG1LD_0LE0RD_0LF---_1LC0LC_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_07 : ~halts (TM_from_str "1RB1LA_1LC0LB_1LG1RD_0RE0LD_0RF---_1RC0RC_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_1RG1LD_0LE0RD_0LF---_1LC0LC_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_08 : ~halts (TM_from_str "1RB1LA_1LC0LB_1RD1LA_1RG0RE_0RF---_1RF0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_1LD1RA_1LG0LE_0LF---_1LF0LG_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_09 : ~halts (TM_from_str "1RB1LA_1LC0LC_0LD0LC_0LE1LA_1RE1RF_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_0RD0RC_0RE1RA_1LE1LF_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_10 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD0LB_0RA0LE_1RD0RF_1RG---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD0RB_0LA0RE_1LD0LF_1LG---_0LE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_11 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD1LB_1RA1RE_0RG0RF_1LC0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD1RB_1LA1LE_0LG0LF_1RC0LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_835_12 : ~halts (TM_from_str "1RB1LA_1LC0LD_0LE1LD_1LB1RE_0RF0RD_0RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_0RE1RD_1RB1LE_0LF0LD_0LG0LD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_13 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LD1LD_1RE0LF_0RD1RA_0LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0RD1RD_1LE0RF_0LD1LA_0RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_14 : ~halts (TM_from_str "1RB1LA_1LC0LE_0RA1LD_0RB0LB_0LF1RC_1RF1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0LA1RD_0LB0RB_0RF1LC_1LF1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_15 : ~halts (TM_from_str "1RB1LA_1LC0LE_0RA1RD_1RG1RE_1LF1RC_0LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_0LA1LD_1LG1LE_1RF1LC_0RD0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_16 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD0LC_1LA0LB_1LG1RF_0RE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1RD0RC_1RA0RB_1RG1LF_0LE1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_17 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD0LC_1RA0LB_0LG1RF_0RE1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1RD0RC_1LA0RB_0RG1LF_0LE1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_18 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD1LC_1RA0LB_---0RF_1RG0LD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1RD1RC_1LA0RB_---0LF_1LG0RD_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_19 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD1LC_1RA0LG_---0RF_1RG0LD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1RD1RC_1LA0RG_---0LF_1LG0RD_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_20 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD1RC_1RF0LA_---0LB_0RG1RF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1RD1LC_1LF0RA_---0RB_0LG1LF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_21 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0LB_1RF0LE_0LA1LD_1LC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1LD0RB_1LF0RE_0RA1RD_1RC1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_22 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0LC_0LA1RF_---1LB_1RD1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1LD0RC_0RA1LF_---1RB_1LD1LG_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_23 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RE0LD_1RA0LA_1LD1RF_0RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1LE0RD_1LA0RA_1RD1LF_0LC1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_835_24 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LA0LD_1RE0LE_0RB1LG_0RD1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RA0RD_1LE0RE_0LB1RG_0LD1LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
