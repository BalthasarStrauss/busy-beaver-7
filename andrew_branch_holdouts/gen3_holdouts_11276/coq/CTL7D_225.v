(* CTL7D_225.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 225) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_225_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_0LG0LA_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_225_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_0RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_0LG0LA_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_225_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_0RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_0LG0LA_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_225_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_0LG0LA_1LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0RG---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_17 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_20 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_21 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_22 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_23 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1RG---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_225_24 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_1LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RC0RF_1RG0LA_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
