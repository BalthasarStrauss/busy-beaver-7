(* CTL7D_2472.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2472) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_00 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA0LD_0LB0LB_1RC0RG_1LB1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA0RD_0RB0RB_1LC0LG_1RB1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0RB0RE_1RD0LF_1LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0LB0LE_1LD0RF_1RG---_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RD1LD_1RA0LF_0RD1RF_0RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LD1RD_1LA0RF_0LD1LF_0LG0RD_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LC_1RA1RE_1LF1RA_1LG1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD1RC_1LA1LE_1RF1LA_1RG1RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_0RA0LD_0LB0LF_1RA0LF_1LE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0LA0RD_0RB0RF_1LA0RF_1RE0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_0LE0LG_1LF1RA_1RA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_0RE0RG_1RF1LA_1LA1LD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LB_0RE0LC_1RC1RA_1RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RB_0LE0RC_1LC1LA_1LG0RE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_07 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LD0LB_1RA1LC_1LF0RF_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RD0RB_1LA1RC_1RF0LF_1LG0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA0LD_1LB0LF_1RA1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA0RD_1RB0RF_1LA1LA_1RD1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_1LC0LC_1RF1RB_---1RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB1RD_1RC0RC_1LF1LB_---1LG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0LE1LD_1RF0LE_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_0RE1RD_1LF0RE_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_1LB0LC_0LD0RF_---0RC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_1RB0RC_0RD0LF_---0LC_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RD_1RF0LE_1LC0LD_1RG0RA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LD_1LF0RE_1RC0RD_1LG0LA_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_13 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RG_1RA0LA_0LF1LA_0LD0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LG_1LA0RA_0RF1RA_0RD0LC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_14 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD0RA_1LE1LC_1LA0LF_0LG---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD0LA_1RE1RC_1RA0RF_0RG---_0RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_15 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD---_1LF1LE_1LD1RA_1LG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0RD---_1RF1RE_1RD1LA_1RG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_16 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LD_1LE0LC_1RA0LD_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1RD_1RE0RC_1LA0RD_1LG---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_17 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1LE0LF_1RA0LD_1LD1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0LB_1RE0RF_1LA0RD_1RD1RD_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2472_18 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0LC_1LA1LC_1RF1RA_1RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0RC_1RA1RC_1LF1LA_1LA1LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_19 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LD1RG_1LF1LE_1RA0LB_1LA1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RD1LG_1RF1RE_1LA0RB_1RA1RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_20 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD1RF_1LA0LA_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD1LF_1RA0RA_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_21 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD1RA_1LE0RF_0LF0RD_0LA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_0LD1LA_1RE0LF_0RF0LD_0RA0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2472_22 : ~halts (TM_from_str "1RB0RF_0LC---_1RA0LD_0LE1LC_1RF1RG_1LD0RC_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA0RD_0RE1RC_1LF1LG_1RD0LC_1LE1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_23 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1LE0LB_0RF0LD_0RG1LA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_1RE0RB_0LF0RD_0LG1RA_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2472_24 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA1RD_1LD1LA_0RG1RA_---0LB_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA1LD_1RD1RA_0LG1LA_---0RB_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
