(* CTL7D_123.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 123) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_1RE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_0LE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LG0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RG0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_0RD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_0RE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RA0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LA0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RB0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LB0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RB0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LB0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RB0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LB0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RB0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LB0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RB0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LB0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RB0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LB0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RC0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LC0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0RD0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0LD0LF_0RD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
