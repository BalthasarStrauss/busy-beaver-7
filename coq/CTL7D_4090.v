(* CTL7D_4090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4090) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_0LG1LE_1RA0LF_1RE1LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_0RG1RE_1LA0RF_1LE1RD_1LD1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RE_1RF0LE_0RC0LD_0LB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LE_1LF0RE_0LC0RD_0RB0LA_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_02 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RA_1LE0LD_1RA0LG_1RC---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1LA_1RE0RD_1LA0RG_1LC---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LF1LD_1RE0LE_0RG1LA_0LD1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RF1RD_1LE0RE_0LG1RA_0RD1RF_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_04 : ~halts (TM_from_str "1RB0RF_0LC0LB_1LD1LC_1LE0RC_1RA1LA_1RG0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_1RD1RC_1RE0LC_1LA1RA_1LG0LD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_05 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD0RB_1RE1LC_0RF---_0RG1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RC_0RD0LB_1LE1RC_0LF---_0LG1LE_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_06 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA0LD_1RA0RE_1LB---_1RG0LC_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA0RD_1LA0LE_1RB---_1LG0RC_0LD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_08 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RE1LD_1LC0LB_---0RA_0RG1LC_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LE1RD_1RC0RB_---0LA_0LG1RC_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA1RD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA1LD_0LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_10 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE1LD_1RB1RG_1RA1LF_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_1LE1RD_1LB1LG_1LA1RF_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_11 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LB_1LE1LC_0RF0LB_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RB_1RE1RC_0LF0RB_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_12 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LA_0RE1LB_1LF0RD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LD1RA_0LE1RB_1RF0LD_1RA0RG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LC1RD_1RE1LB_1LE1LF_1LC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RC1LD_1LE1RB_1RE1RF_1RC0RG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1RG0RD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_15 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1LB0LD_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1RB0RD_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_16 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RA_1LE1LA_1RA0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LA_1RE1RA_1LA0RD_1LG0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_17 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD0LC_1LE1RA_1LC1LE_1RG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1LD0RC_1RE1LA_1RC1RE_1LG0LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_18 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LC_0LE1RA_1LC1LE_0RE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RC_0RE1LA_1RC1RE_0LE1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_19 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_0LC0RE_0RA0LD_0LC1RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_0RC0LE_0LA0RD_0RC1LG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_20 : ~halts (TM_from_str "1RB0RF_1LC0LA_---0LD_1RE0LG_0RF1LB_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---0RD_1LE0RG_0LF1RB_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_21 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1LD_1LE0RB_1RA0LB_1RG1LE_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1RD_1RE0LB_1LA0RB_1LG1RE_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1RC_1RE---_1LF1RB_1LG1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LD1LC_1LE---_1RF1LB_1RG1RF_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4090_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA1LD_1LE---_1RB1LG_1RE0LD_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA1RD_1RE---_1LB1RG_1LE0RD_0LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4090_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LC_1LA1LG_1RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RC_1RA1RG_1LA0LE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
