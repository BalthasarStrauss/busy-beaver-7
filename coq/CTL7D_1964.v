(* CTL7D_1964.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1964) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LC_0RE0LF_1LC---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RC_0LE0RF_1RC---_0LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_01 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LC_0RE0LF_1LC---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RC_0LE0RF_1RC---_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_02 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LG_0RE0LF_1LC---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RG_0LE0RF_1RC---_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_03 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LG_0RE0LF_1LC---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RG_0LE0RF_1RC---_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_04 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0LC_1LE0LF_0RF0LD_1LD1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LD0RC_1RE0RF_0LF0RD_1RD1RA_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_05 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RF1RD_1LE1LG_1LA0LF_1LG---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LF1LD_1RE1RG_1RA0RF_1RG---_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_06 : ~halts (TM_from_str "1RB1RG_0LC0RC_---1RD_1RE0RA_0LF1LC_1LA1LF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_---1LD_1LE0LA_0RF1RC_1RA1RF_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_07 : ~halts (TM_from_str "1RB1RG_0LC0RC_0LE1RD_1LE0RB_1RF0LD_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_0RE1LD_1RE0LB_1LF0RD_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_08 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_1LE0LC_1LF1RF_1LB0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_1RE0RC_1RF1LF_1RB0RE_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_09 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_1LE0LC_1LF1RF_1LB0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_1RE0RC_1RF1LF_1RB0RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_10 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_1LE0LC_1LF1RF_1LB0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_1RE0RC_1RF1LF_1RB0RE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_11 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RA1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LA1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_12 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE0LD_1LC1LF_0RF0RA_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE0RD_1RC1RF_0LF0LA_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_13 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE0RD_1LA1LD_1LF---_1LD0LG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE0LD_1RA1RD_1RF---_1RD0RG_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_14 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_1LC0LA_---0RF_0RA1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE1RD_1RC0RA_---0LF_0LA1LA_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_15 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_1LC0LG_---1RF_1LC1LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE1RD_1RC0RG_---1LF_1RC1RG_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_16 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF0LD_1LE1LE_1LC0LE_1RE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF0RD_1RE1RE_1RC0RE_1LE0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_17 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RF0RD_1LE0RE_0LF1LD_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LF0LD_1RE0LE_0RF1RD_1LA0RD_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_18 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LD1LC_1RE0LA_0RF---_1RA0LD_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_0RD1RC_1LE0RA_0LF---_1LA0RD_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_19 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_0RE0LC_1RE1RF_1RG---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_0LE0RC_1LE1LF_1LG---_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_20 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_0RE1RF_---1LC_0RB0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_0LE1LF_---1RC_0LB0LG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_21 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---0LF_1LC1RA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---0RF_1RC1LA_0RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_22 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---0LF_1LC1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---0RF_1RC1LA_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_23 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---0LF_1LC1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---0RF_1RC1LA_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1964_24 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---1LF_0RB0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---1RF_0LB0LG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
