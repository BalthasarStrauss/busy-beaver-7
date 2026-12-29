(* CTL7D_235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_1RG1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_1RF1RD_1LG1RC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_05 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_06 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_09 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_13 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_15 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_16 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_17 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_18 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_19 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_20 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_21 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_22 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_235_24 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0RG1LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
