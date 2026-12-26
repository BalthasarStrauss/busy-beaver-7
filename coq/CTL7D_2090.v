(* CTL7D_2090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2090) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RA0LD_1LE0LB_1RD0RA_1LC1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LA0RD_1RE0RB_1LD0LA_1RC1RE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1LD_---0RA_1RA0RC_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1RD_---0LA_1LA0LC_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_0RF0RF_0LC0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_0LF0LF_0RC0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_1LE1RB_0LC0RD_1RA---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RF0RD_1RE1LB_0RC0LD_1LA---_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF1LD_0RE0LE_1RB0LB_0LD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RF1RD_0LE0RE_1LB0RB_0RD1LA_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0LC0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0RC0LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LE0LB_1RF0LC_1RD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_1RE0RB_1LF0RC_1LD0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1RE1LE_1LD1LB_---1RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_1LE1RE_1RD1RB_---1LA_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF1LD_1RE0LC_1RA0LD_1LE---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LF1RD_1LE0RC_1LA0RD_1RE---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_10 : ~halts (TM_from_str "1RB1RG_1LC0RG_---0LD_1RE0LE_1RF1LC_1LA0LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_---0RD_1LE0RE_1LF1RC_1RA0RB_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_11 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD0RD_1RB0LE_0LF1LC_1LA0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD0LD_1LB0RE_0RF1RC_1RA0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_12 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD0RD_1RB0LE_0LF1LC_1LG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD0LD_1LB0RE_0RF1RC_1RG0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_13 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LE1RD_0LB0RB_---1LF_1RB0LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RE1LD_0RB0LB_---1RF_1LB0RF_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_14 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1RD_0RF0LE_1LB0RE_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF1LD_0LF0RE_1RB0LE_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_15 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1RD_0RF1LE_---1LC_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF1LD_0LF1RE_---1RC_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_16 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1RD_0RF1LE_0LF1LE_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF1LD_0LF1RE_0RF1RE_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_17 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1RD_0RF1LE_1LC0RD_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF1LD_0LF1RE_1RC0LD_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_18 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RA1LD_0LE---_1LF1LB_1RB1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LA1RD_0RE---_1RF1RB_1LB1RE_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_19 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RE1LD_1LB1LF_1RA0LF_0LE1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LE1RD_1RB1RF_1LA0RF_0RE1LC_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2090_20 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RF1LD_0RE1LE_0LF1RC_1RA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LF1RD_0LE1RE_0RF1LC_1LA0RE_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_21 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LA0LD_1RE0LC_1RE0RF_1LA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RA0RD_1LE0RC_1LE0LF_1RA---_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_22 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LA0LD_1RE0LC_1RF---_1RE0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RA0RD_1LE0RC_1LF---_1LE0LC_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_23 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD1LC_1RE0LD_0RF1RF_1LB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RD1RC_1LE0RD_0LF1LF_1RB1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2090_24 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LF0LD_1RE---_0RC0RB_1LF0LA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RF0RD_1LE---_0LC0LB_1RF0RA_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
