(* CTL7D_5923.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5923) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_00 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LG1LD_0LE1LF_1RF---_0RG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_0RG1RD_0RE1RF_1LF---_0LG0RC_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_01 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LF_0RA0LG_0RE0LB_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1RE1RF_0LA0RG_0LE0RB_1LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_02 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LG1LD_1LE1LF_1RE0RA_0RE0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0RG1RD_1RE1RF_1LE0LA_0LE0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_1RA0LF_0LC1LD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RG_1LA0RF_0RC1RD_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RA1RE_0RB0RF_0LC0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_0LG---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RF_0RC0RE_0RG---_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LA1LD_0RA1LE_0LC0LF_0LG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RA1RD_0LA1RE_0RC0RF_0RG0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_1RC0LE_0RC0LF_1LE0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LA1RD_1LC0RE_0LC0RF_1RE0RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_08 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RA0LC_0RE0LE_0LF0RB_1LG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RD_0LA0RC_0LE0RE_0RF0LB_1RG0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_09 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA0LD_1LC1LG_1LF0RE_1LB---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA0RD_1RC1RG_1RF0LE_1RB---_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_10 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LD_0RA0LG_---0RF_1LB0RF_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RD_0LA0RG_---0LF_1RB0LF_1RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5923_11 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LG_---0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RG_---0LA_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5923_12 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0RF_0RA0LF_0LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0LF_0LA0RF_0RG0LA_0RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5923_13 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LE0LD_1RC0LG_---0LF_0RA0RB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RE0RD_1LC0RG_---0RF_0LA0LB_0RF0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_14 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA1LD_0RA0LE_1LG1LF_0RB0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LA1RD_0LA0RE_1RG1RF_0LB0LF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_15 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_1LE1LE_1RA1LF_1LG0RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0RD_1RE1RE_1LA1RF_1RG0LA_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_16 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LD0LC_1RE1LF_0RB---_0RG0LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0RD0RC_1LE1RF_0LB---_0LG0RG_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_17 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_0RA1LE_1RG0LF_0RC0LB_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_0LA1RE_1LG0RF_0LC0RB_0RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_18 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_0RA1LE_1RG0LF_1RG0LB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_0LA1RE_1LG0RF_1LG0RB_1RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_19 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_1RB1LE_0RA0LF_1RE0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_1LB1RE_0LA0RF_1LE0RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_20 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LC0RD_0LB0RE_0RF0RC_1LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RC0LD_0RB0LE_0LF0LC_1RG---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_21 : ~halts (TM_from_str "1RB1RB_0LC1RC_1LF1RD_1RE0RD_1LA1LC_0LG1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LC_1RF1LD_1LE0LD_1RA1RC_0RG1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_22 : ~halts (TM_from_str "1RB1RB_1LC1RC_1LG0LD_1LE1LA_1LF---_0LC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LC_1RG0RD_1RE1RA_1RF---_0RC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_23 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_---0LE_0RE1LB_1RC1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_---0RE_0LE1RB_1LC1RG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5923_24 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_1LG0LE_0RE1LB_1RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_1RG0RE_0LE1RB_1LC0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
