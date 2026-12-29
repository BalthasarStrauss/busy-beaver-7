(* CTL7D_127.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 127) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RB0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LB0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RC0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LC0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RD0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LD0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_127_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RE0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LE0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
