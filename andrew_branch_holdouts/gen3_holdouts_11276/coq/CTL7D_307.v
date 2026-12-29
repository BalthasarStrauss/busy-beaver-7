(* CTL7D_307.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 307) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_00 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_01 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_02 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_03 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_04 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_05 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_06 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_07 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_08 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_09 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_10 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_11 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_12 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_13 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_14 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_15 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_16 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_17 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_18 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_19 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_20 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_21 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_22 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_23 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_24 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1LA_1RE0RD_1LC0LB_0LA1RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
