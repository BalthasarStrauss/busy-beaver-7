(* CTL7D_6152.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_01 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA1RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF0LD_1LE0LC_0LC1LA_1RA0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF0RD_1RE0RC_0RC1RA_1LA0LC_---1LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_1LE1LE_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LE0RD_1RE1RE_1LB0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0LC_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0RC_1RF---_0RC0RE_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_05 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LB_0LE1RC_---1LF_1RE1LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD0RB_0RE1LC_---1RF_1LE1RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_06 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD---_0RE1RG_1LF1RA_1LB0LF_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD---_0LE1LG_1RF1LA_1RB0RF_0LB0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_07 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_1LB1LE_0LF1LG_1LG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_1RB1RE_0RF1RG_1RG---_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_08 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_0LC1LE_0RF1LA_1RG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_0RC1RE_0LF1RA_1LG0RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_09 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1RD_1LE0LG_0RB0LF_1LF1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD1LD_1RE0RG_0LB0RF_1RF1RA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RA0RG_0LB---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_1LA0LG_0RB---_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_11 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RA0LD_0RC1LE_1RE0LF_---1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LA0RD_0LC1RE_1LE0RF_---1RG_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_12 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LD1LC_0RA1LF_0RF1RA_1LB1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_1RD1RC_0LA1RF_0LF1LA_1RB1RG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LC0LD_1LE0LC_1RA1RF_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RC0RD_1RE0RC_1LA1LF_0LA0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_14 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_0LD1RA_1LE0LD_0RG0RF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD---_0RD1LA_1RE0RD_0LG0LF_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_15 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_0RA0LD_---1RA_1RG1RB_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RC_0LA0RD_---1LA_1LG1LB_0RF1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_16 : ~halts (TM_from_str "1RB0RF_0LC1RA_0LF1LD_0LE1LC_1RE0RA_1LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_0RF1RD_0RE1RC_1LE0LA_1RG1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_17 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LE0RF_0RD1LB_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RE0LF_0LD1RB_0LG1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_18 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB0LA_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB0RA_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE1LA_0RB0RG_1LD1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE1RA_0LB0LG_1RD1RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_20 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LD_1LE0LC_1LA0LG_1LD0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RD_1RE0RC_1RA0RG_1RD0LA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_21 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LA_1LE---_0LE1RA_1LF0RG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD1RA_1RE---_0RE1LA_1RF0LG_0LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_22 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0LE_1LE1RA_0RE1LC_1RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0RE_1RE1LA_0LE1RC_1LB1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6152_23 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD---_1LD0LE_0LE1RA_0RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD---_1RD0RE_0RE1LA_0LG0LF_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6152_24 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RC_1LF0LE_1LE0LD_1RA0RG_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LC_1RF0RE_1RE0RD_1LA0LG_1LF0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
