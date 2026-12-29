(* CTL7D_199.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 199) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_15 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_16 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_17 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_18 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1RG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1LG1LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_20 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1RG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1LG1LB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1RG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1LG1LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_23 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1RG1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1LG1LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_199_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1RG1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1LG1LB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
