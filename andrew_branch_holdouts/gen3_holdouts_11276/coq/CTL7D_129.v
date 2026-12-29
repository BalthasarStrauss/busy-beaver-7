(* CTL7D_129.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 129) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_00 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LC1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RC1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_01 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LD1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RD1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_02 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LD1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RD1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_03 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LD1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RD1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_04 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LE1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RE1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_05 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LF1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RF1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_06 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LF1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RF1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_07 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LF1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RF1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_08 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LF1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RF1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_09 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LG1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RG1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_10 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LG1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RG1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_11 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LG1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RG1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_0LG1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0RG1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_13 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RA1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LA1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RA1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LA1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_15 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RA1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LA1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_16 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RA1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LA1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_17 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RB1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LB1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_18 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RB1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LB1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_19 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RB1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LB1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_20 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RB1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LB1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_21 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RC1LD_1RE0LA_---0RF_0LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LC1RD_1LE0RA_---0LF_0RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_22 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RC1LD_1RE0LA_---0RF_0RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LC1RD_1LE0RA_---0LF_0LC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_129_23 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RC1LD_1RE0LA_---0RF_1LC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LC1RD_1LE0RA_---0LF_1RC0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_129_24 : ~halts (TM_from_str "1RB1LA_1LA1LC_0RC1LD_1RE0LA_---0RF_1RC0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_0LC1RD_1LE0RA_---0LF_1LC0LG_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
