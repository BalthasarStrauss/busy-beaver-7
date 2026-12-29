(* CTL7D_288.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 288) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_00 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_01 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_02 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_03 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_04 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_05 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_07 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_08 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_09 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_10 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_11 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_12 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_13 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LC_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_14 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_15 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_16 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LD_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_17 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_18 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_19 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_20 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_21 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_22 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_23 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_288_24 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
