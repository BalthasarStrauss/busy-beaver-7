(* CTL7D_6947.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6947) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_00 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RA0LD_0LE1LG_0LF1RF_1LB0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LA0RD_0RE1RG_0RF1LF_1RB0RD_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_01 : ~halts (TM_from_str "1RB0RC_1LC0RC_0RE0LD_1RC0LC_0LA1RF_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_0LE0RD_1LC0RC_0RA1LF_1LG---_1LA0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_02 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD0RB_1LE1LF_0LA0LG_0LD1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_0LD0LB_1RE1RF_0RA0RG_0RD1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_03 : ~halts (TM_from_str "1RB0RC_1RC0RA_0LD0RF_1LA1LE_1LG0LC_1RE---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0RD0LF_1RA1RE_1RG0RC_1LE---_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_04 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LC0LD_1RA1RE_1LD0RF_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RA_1RC0RD_1LA1LE_1RD0LF_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_05 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RF_1LA1LE_---0LA_1LF1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LF_1RA1RE_---0RA_1RF1LG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_06 : ~halts (TM_from_str "1RB0RD_0LC0LA_1LE1LA_0LC1RF_1RC0LC_1RG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_1RE1RA_0RC1LF_1LC0RC_1LG---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_07 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LA0LB_0RE1RC_0RF---_1LG1LC_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LD_1RA0RB_0LE1LC_0LF---_1RG1RC_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6947_08 : ~halts (TM_from_str "1RB0RD_0RC0RE_0LD---_1RE0LF_1RF0RG_1LD1LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_0RD---_1LE0RF_1LF0LG_1RD1RF_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_09 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RF0LD_0RE0LD_0LB1RD_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LF0RD_0LE0RD_0RB1LD_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_10 : ~halts (TM_from_str "1RB0RD_1LC0LG_---1RA_0RE0RB_0RF0LF_1LF1LA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_---1LA_0LE0LB_0LF0RF_1RF1RA_0RA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_11 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_0RE1LA_1LC1RC_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA0RB_0LE1RA_1RC1LC_0LC1LG_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_12 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RC_1RG1LE_0RF1LB_---1RA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LC_1LG1RE_0LF1RB_---1LA_1LA0LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_13 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0LA_1RA0LE_0RG1RF_0LD---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0RA_1LA0RE_0LG1LF_0RD---_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6947_14 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LE_0LC0LE_1LD1RG_1RE---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RE_0RC0RE_1RD1LG_1LE---_0LB0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_15 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LC1LA_0LG1LE_1RE0RF_---0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RC1RA_0RG1RE_1LE0LF_---0LG_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6947_16 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB1RD_1RF---_1LB1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB1LD_1LF---_1RB1LG_1RF0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6947_17 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RC_0RD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LC_0LD0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6947_18 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RC_0RD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LC_0LD0LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_19 : ~halts (TM_from_str "1RB0RE_0LC1LA_---1LD_1RD1LE_1LF1RA_1LB0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RA_---1RD_1LD1RE_1RF1LA_1RB0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_20 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0RD_1LA1LB_1RG0RF_1RB0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0LD_1RA1RB_1LG0LF_1LB0RB_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6947_21 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1LC0LD_0LF0RF_0RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA0RD_1RC0RD_0RF0LF_0LA0LG_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD1LC_1RA0LG_1RB0RF_1RD0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD1RC_1LA0RG_1LB0LF_1LD0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_23 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RG_1RA1LD_0LF1RE_1RD1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB0LG_1LA1RD_0RF1LE_1LD1RB_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6947_24 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LC1LD_1RG1RA_---0RF_0RC0LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1RC1RD_1LG1LA_---0LF_0LC0RC_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
