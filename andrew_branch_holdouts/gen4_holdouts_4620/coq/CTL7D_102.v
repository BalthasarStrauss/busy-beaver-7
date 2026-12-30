(* CTL7D_102.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 102) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LA_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RA_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LA_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RA_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LA_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RA_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LA_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RA_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LB_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RB_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LB_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RB_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LB_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RB_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LB_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RB_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LC_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RC_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LC_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RC_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LC_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RC_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LD_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RD_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LD_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RD_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LD_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RD_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LD_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RD_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LE_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RE_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LE_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RE_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LE_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RE_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LE_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RE_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LF_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RF_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LF_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RF_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_102_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF0LF_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF0RF_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
