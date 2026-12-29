(* CTL7D_126.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 126) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_0RD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_0RE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LE0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RE0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_0RD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_0LE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LF0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RF0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_1LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_1RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_1RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_1LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1LG0RF_1RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1RG0LF_1LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_0LD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_0RD0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_126_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_0LE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_0RE0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_0RD0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_0LD0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_126_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_---1LD_1RE0LA_1RA0RF_0RE0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_---1RD_1LE0RA_1LA0LF_0LE0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
