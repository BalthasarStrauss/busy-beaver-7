(* CTL7D_643.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 643) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RD0LC_0RA0LG_1RF1LE_1LG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LD0RC_0LA0RG_1LF1RE_1RG1LC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_01 : ~halts (TM_from_str "1RB0RE_1LC---_1RD1RC_0RE0LF_0RF1RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LD1LC_0LE0RF_0LF1LA_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RE1LD_1RA0LG_1LC0LF_1RC0RD_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LE1RD_1LA0RG_1RC0RF_1LC0LD_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_03 : ~halts (TM_from_str "1RB0RE_1LC---_1RG0LD_1RE0LC_1LF1LE_1RG0LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LG0RD_1LE0RC_1RF1RE_1LG0RC_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_04 : ~halts (TM_from_str "1RB0RE_1LC0LA_0RF0LD_1LE0RG_0LC0LB_1RD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0LF0RD_1RE0LG_0RC0RB_1LD1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_05 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_0LE0RB_1RF0LF_1RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_0RE0LB_1LF0RF_1LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_06 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF---_0LF0RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF---_0RF0LG_0RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_07 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF---_1RB0RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF---_1LB0LG_0RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_08 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF---_1RB1RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF---_1LB1LG_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_09 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF0RG_0LF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF0LG_0RF1LA_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_10 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF1RG_0LG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF1LG_0RG1RE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_11 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD1LB_0LE0LC_1RF1LG_1RB0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD1RB_0RE0RC_1LF1RG_1LB0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_12 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RD0LB_0LA1RE_0RD0RF_0LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LD0RB_0RA1LE_0LD0LF_0RD0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_13 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RF1LD_0LE0LD_1LB1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LF1RD_0RE0RD_1RB1LF_1LB0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_---0LD_1RE1RA_1LF1RF_1LG0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_---0RD_1LE1LA_1RF1LF_1RG0LA_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD0LB_0RE1RG_1RF1RD_1RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0RD0RB_0LE1LG_1LF1LD_1LA0LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_16 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD1LD_1RE1LC_0RF0RC_0RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0RD1RD_1LE1RC_0LF0LC_0LG1LA_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_17 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD1LB_1RF1RA_1RC1RE_1RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD1RB_1LF1LA_1LC1LE_1LA1LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_18 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD1LB_1RF1RA_1RC1RE_1RA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD1RB_1LF1LA_1LC1LE_1LA1LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_643_19 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RF1LD_1RA0LD_---0RF_1LB1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LF1RD_1LA0RD_---0LF_1RB1LG_0LA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_20 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LC1LD_1RA1LA_---0RF_1RA1RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RC1RD_1LA1RA_---0LF_1LA1LG_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_21 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LA_1RE0LC_1LB0RF_1RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1RA_1LE0RC_1RB0LF_1LE0LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_22 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LB_1RA0LG_---0RF_0RD1RF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1RB_1LA0RG_---0LF_0LD1LF_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_23 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1RC_0RE1LB_---1RF_1RA0RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1LC_0LE1RB_---1LF_1LA0LG_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_643_24 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE0LD_1LB1RF_1RA1LE_0RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE0RD_1RB1LF_1LA1RE_0LG---_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
