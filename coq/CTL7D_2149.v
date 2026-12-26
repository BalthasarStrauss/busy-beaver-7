(* CTL7D_2149.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2149) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_00 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1RF_0LB1LE_1LB0LD_---0RA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD1LF_0RB1RE_1RB0RD_---0LA_1RD0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_01 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_02 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_03 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_04 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_05 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_06 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_07 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_08 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_09 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_10 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_11 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_12 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_13 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_1LA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_1RA1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_14 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RG_1LE1LD_0LF1RB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LG_1RE1RD_0RF1LB_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_15 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_16 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RG_1LE1LD_1LF1RB_0RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD0LG_1RE1RD_1RF1LB_0LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_17 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1LA_1LE1LD_0RF0RC_0RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1RA_1RE1RD_0LF0LC_0LA1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_18 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1LA_1LE1LD_0RF1RB_0RA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1RA_1RE1RD_0LF1LB_0LA1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_19 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RA_0LF0RE_1LC---_0RA1LB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1LA_0RF0LE_1RC---_0LA1RB_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_20 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD---_0RE1LG_1LF0LE_1LD0LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD---_0LE1RG_1RF0RE_1RD0RB_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_21 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD---_0RE1RG_1LF0LE_1LD0LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD---_0LE1LG_1RF0RE_1RD0RB_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2149_22 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD0LA_1LE0RF_1LB1RE_1RG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD0RA_1RE0LF_1RB1LE_1LG0RC_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_23 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1RA_1LE1LF_1LD---_0RG1LB_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1LA_1RE1RF_1RD---_0LG1RB_1RD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2149_24 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LC0LD_1RF1RE_0LF---_0RA1LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RC0RD_1LF1LE_0RF---_0LA1RA_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
