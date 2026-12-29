(* CTL7D_122.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 122) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LB0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RB0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LC0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RC0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LC0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RC0LF_0RE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LC0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RC0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LC0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RC0LF_1RE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LC0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RC0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LC0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RC0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LD0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RD0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_0LE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LE0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RE0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_0LF0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_0RF0LF_0LE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
