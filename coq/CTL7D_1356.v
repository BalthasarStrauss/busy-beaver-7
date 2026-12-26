(* CTL7D_1356.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1356) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF1RG_1LA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF1LG_1RA0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF1RG_1RA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF1LG_1LA0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF1RG_1RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF1LG_1LA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF1RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF1LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1RA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1LA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1RA1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_0LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_0RE0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_0LE1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_0RE1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_1RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_1LA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF0RG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF0LG_1RA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF1RG_0LE0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF1LG_0RE0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF1RG_1LA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF1LG_1RA0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_0LC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_0RC0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_0LC0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_0RC0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_1LD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_1RD0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_1LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_1RD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_1RG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1356_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_1RF1RG_0LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_1LF1LG_0RE0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
