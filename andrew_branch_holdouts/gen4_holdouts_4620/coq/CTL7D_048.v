(* CTL7D_048.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 48) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1RG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
