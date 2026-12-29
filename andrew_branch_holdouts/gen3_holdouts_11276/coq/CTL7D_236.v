(* CTL7D_236.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 236) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_00 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_01 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_03 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_05 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_06 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_09 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_13 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_15 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_16 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_17 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_18 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_19 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_20 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_21 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_22 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_24 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0RG1RB_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LD_1LF1RE_0RA0RB_0LG1LB_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
