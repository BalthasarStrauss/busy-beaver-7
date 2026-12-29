(* CTL7D_131.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 131) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LE1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RE1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LE1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RE1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LE1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RE1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LF1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RF1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LG1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RG1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LG1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RG1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LG1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RG1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LG1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RG1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RA1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LA1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RA1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LA1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RA1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LA1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RA1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LA1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RB1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LB1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RB1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LB1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RB1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LB1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RB1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LB1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RC1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LC1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RC1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LC1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RC1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LC1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_131_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RC1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LC1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_131_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_1RD1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1LD1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
