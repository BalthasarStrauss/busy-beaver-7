(* CTL7D_6868.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6868) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_00 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RE_1LC0LA_0RF1LB_0RE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LE_1RC0RA_0LF1RB_0LE0LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE1LD_1LB0RE_0RF0RC_0RA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LE1RD_1RB0LE_0LF0LC_0LA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_02 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RF_1LD0LE_1RC1LE_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LF_1RD0RE_1LC1RE_1LG1RD_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RF_1LE---_0LA0LB_1LA0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LF_1RE---_0RA0RB_1RA0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6868_04 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1RE_1LA0LA_1RF1RG_1LF0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1LD1LE_1RA0RA_1LF1LG_1RF0LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_05 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0LC_0RE0LF_1LF1RE_0LC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0RC_0LE0RF_1RF1LE_0RC0LG_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0LC_0RE0LF_1LF1RE_1LB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0RC_0LE0RF_1RF1LE_1RB0LG_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RE_1LA0LA_1LF1LB_---1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LE_1RA0RA_1RF1RB_---1RG_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6868_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0LD_0LE0LA_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0RD_0RE0RA_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_09 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0RG1RC_---0RF_0RD0LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0LG1LC_---0LF_0LD0RF_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_10 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_1LB1RC_0RF0LC_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_1RB1LC_0LF0RC_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_---0RD_0RF1LE_1LD1RA_1RG1LF_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---0LD_0LF1RE_1RD1LA_1LG1RF_0RE1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_---0RD_0RF1LE_1LD1RA_1RG1LF_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---0LD_0LF1RE_1RD1LA_1LG1RF_1LB1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD1RD_1LG1LE_---0RF_---1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LD1LD_1RG1RE_---0LF_---1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_14 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RE_1LB1RD_1RF---_0RB1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LE_1RB1LD_1LF---_0LB1LG_1LF0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_15 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RA_1RE0LE_0RG1LF_0LB0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LA_1LE0RE_0LG1RF_0RB0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_16 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RF_0LD1LE_0LA0LE_0RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LF_0RD1RE_0RA0RE_0LG---_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_17 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RC_0LD0LE_0LF1LG_1RF0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LC_0RD0RE_0RF1RG_1LF0LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_18 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA0RG_1RF1LE_1LD---_1LA1LC_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0RA0LG_1LF1RE_1RD---_1RA1RC_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_19 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RC_1LG1LE_0LF1LD_1RA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LC_1RG1RE_0RF1RD_1LA1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_20 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1LF0LE_0RF---_0LG0LB_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LB_1RF0RE_0LF---_0RG0RB_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6868_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LB1LE_1LF1LC_0RA1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RB1RE_1RF1RC_0LA1LA_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_22 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD1LF_0LA0RE_1LA0RC_1RE0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD1RF_0RA0LE_1RA0LC_1LE0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_---1LE_1LF1LB_1RD0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LC_---1RE_1RF1RB_1LD0RG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6868_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_1LB1LE_0LF1LG_0LD---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LC_1RB1RE_0RF1RG_0RD---_1RD1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
