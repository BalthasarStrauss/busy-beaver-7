(* CTL7D_130.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 130) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RD1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LD1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RE1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LE1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RF1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LF1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RF1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LF1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RF1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LF1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RF1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LF1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RG1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LG1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RG1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LG1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RG1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LG1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RG1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LG1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LA1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RA1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LA1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RA1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LA1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RA1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LA1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RA1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LB1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RB1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LB1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RB1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LB1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RB1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LB1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RB1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LC1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RC1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LC1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RC1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LC1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RC1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LC1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RC1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_130_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_130_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LD1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RD1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
