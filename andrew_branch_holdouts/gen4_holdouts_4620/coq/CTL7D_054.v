(* CTL7D_054.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 54) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RB_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RB_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RC_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RC_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RC_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RD_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RD_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RE_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RE_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RE_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RF_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RF_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RG_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0RG_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LA_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LA_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LA_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LB_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LB_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LB_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LC_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LC_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LC_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_054_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC0LD_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
