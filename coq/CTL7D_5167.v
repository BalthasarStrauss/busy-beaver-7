(* CTL7D_5167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_00 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RG1LD_0LE---_0LF0LE_1LB0RF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LG1RD_0RE---_0RF0RE_1RB0LF_0LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RF0LD_1LA0LF_0LA0RA_0RG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LF0RD_1RA0RF_0RA0LA_0LG0RB_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5167_02 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RE0LD_1LB0LG_0RA1RE_1LE1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LE0RD_1RB0RG_0LA1LE_1RE1RB_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_03 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RG_1LE0RE_1RA0LF_1LD1RF_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LG_1RE0LE_1LA0RF_1RD1LF_1RE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_04 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RF1LD_0LE0RG_1RF1LB_1RD---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LF1RD_0RE0LG_1LF1RB_1LD---_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_05 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LB0LD_1LE0LB_1RF1LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_1RB0RD_1RE0RB_1LF1RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_06 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LF1LF_1LG1LF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RF1RF_1RG1RF_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_07 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LA0LD_0RE1LE_0LF1RF_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1RA0RD_0LE1RE_0RF1LF_1LA1RG_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_08 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD0LC_0LE1LF_0RG0LB_---1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LD0RC_0RE1RF_0LG0RB_---1LG_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LB_1RE1LG_0RE0RF_1RB1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RB_1LE1RG_0LE0LF_1LB1LE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LC0LB_---1RF_0RA1RE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_1RC0RB_---1LF_0LA1LE_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_11 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE1LD_1LC0LB_---1LF_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LE1RD_1RC0RB_---1RF_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_12 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_0RE0LB_1LC1LE_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_0LE0RB_1RC1RE_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_13 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RB1RA_0RE0LE_1RC1RG_0LD1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0LB1LA_0LE0RE_1LC1LG_0RD1RB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_14 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0RD_1RC0LE_1LF---_1LC0LB_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA0LD_1LC0RE_1RF---_1RC0RB_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_15 : ~halts (TM_from_str "1RB0RD_1LC1RF_---1LD_1RA0LE_1LB0LF_0RG0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_---1RD_1LA0RE_1RB0RF_0LG0RG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_16 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LA1LD_1RA0LE_1LF0LG_---1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RA1RD_1LA0RE_1RF0RG_---1LG_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_17 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD0RF_1LD0LE_1RE1LB_1RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1LD0LF_1RD0RE_1LE1RB_1LA1LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5167_18 : ~halts (TM_from_str "1RB0RD_1RC0RA_0RD1RG_1RE0LE_1LF1LE_0RG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0LD1LG_1LE0RE_1RF1RE_0LG1RD_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_19 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LD1LA_1RG0LE_0LC1LF_1LD---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_0RD1RA_1LG0RE_0RC1RF_1RD---_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_20 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1LE_1RG1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1RE_1LG1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_21 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LC1RD_1LE0LB_1RF1LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RC1LD_1RE0RB_1LF1RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5167_22 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1RD_1LB---_1RF1RG_1LA1LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE1LD_1RB---_1LF1LG_1RA1RA_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_23 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LE0RA_1RD0LF_0LB0RF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RE0LA_1LD0RF_0RB0LF_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5167_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE0LD_0LB1LA_0RF0LD_1RG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE0RD_0RB1RA_0LF0RD_1LG---_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
