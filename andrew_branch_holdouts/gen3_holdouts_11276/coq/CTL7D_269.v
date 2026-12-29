(* CTL7D_269.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 269) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_00 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_01 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_02 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_03 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_04 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_05 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_06 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_07 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_08 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1RG1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_09 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_12 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_13 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_15 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_16 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_17 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_18 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_19 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_20 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_21 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_22 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_23 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_269_24 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
