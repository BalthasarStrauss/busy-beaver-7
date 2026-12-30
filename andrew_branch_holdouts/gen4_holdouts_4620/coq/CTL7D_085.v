(* CTL7D_085.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 85) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RA_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LA_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RB_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LB_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RB_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LB_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RB_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LB_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RC_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LC_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RC_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LC_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RD_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LD_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RD_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LD_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RD_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LD_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RE_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LE_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RE_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LE_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RE_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LE_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RF_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LF_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RF_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LF_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RF_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LF_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LG_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF0RG_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF0LG_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LA_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RA_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LA_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RA_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LA_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RA_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LB_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RB_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LB_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RB_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LB_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RB_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LC_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RC_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_085_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1LC_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1RC_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
