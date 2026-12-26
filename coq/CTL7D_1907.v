(* CTL7D_1907.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1907) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_00 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RG_1LE1LD_1RF1RB_---1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LG_1RE1RD_1LF1LB_---1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_01 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LA_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RA_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LA_1LE1LD_1RA0LE_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RA_1RE1RD_1LA0RE_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_03 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LA_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RA_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LF_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RF_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_05 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LF_1LE1LD_1RA0LE_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RF_1RE1RD_1LA0RE_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_06 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LF_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RF_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_07 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LG_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RG_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_08 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LG_1LE1LD_1RA0LE_---1RC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RG_1RE1RD_1LA0RE_---1LC_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_09 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LG_1LE1LD_1RA0LE_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RG_1RE1RD_1LA0RE_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_10 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LG_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RG_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_11 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RA_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LA_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_12 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RA_1LE1LD_1RA0LE_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LA_1RE1RD_1LA0RE_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_13 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RA_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LA_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_14 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_15 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_16 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1LG_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_17 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_18 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1RC_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_19 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_20 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1RC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1LC_0LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_21 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1RC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1LC_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_22 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1LG_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_23 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1907_24 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_0RA1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_0LA1RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
