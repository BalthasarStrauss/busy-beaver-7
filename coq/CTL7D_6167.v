(* CTL7D_6167.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6167) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0RD_1LA1LE_0LF---_1LG0RC_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LF0LD_1RA1RE_0RF---_1RG0LC_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_---0LD_0RD0RE_1LF1RG_1LA0LC_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_---0RD_0LD0LE_1RF1LG_1RA0RC_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_02 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LE1RD_0RE---_0RF0LA_1LB1RF_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_1RE1LD_0LE---_0LF0RA_1RB1LF_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_0RD0LA_1LE1RD_0LF1LC_1LC---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_0LD0RA_1RE1LD_0RF1RC_1RC---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_04 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LB_1LE0LC_1LA0RA_1LD0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RB_1RE0RC_1RA0LA_1RD0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_05 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0RA_0RE0RB_1RF1LC_1LC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD0LA_0LE0LB_1LF1RC_1RC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6167_06 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RG1LD_0RD0LE_0LF1LG_1RC---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1LG1RD_0LD0RE_0RF1RG_1LC---_1LA1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_07 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_1LE0LF_0RA1LF_0RA0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RD_1RE0RF_0LA1RF_0LA0RG_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6167_08 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_0RD0RA_0LG1LF_1RD1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_0LD0LA_0RG1RF_1LD1RE_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_09 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LC_---1LE_1RF0LE_0RB0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RC_---1RE_1LF0RE_0LB0RG_1RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_10 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0RE---_1LF1RG_1LG0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0LE---_1RF1LG_1RG0RA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_11 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LD_1LE1RG_1LF1LF_1LE0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RD_1RE1LG_1RF1RF_1RE0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0LE_0RE1RF_1LE0LA_1LG1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1LD0RE_0LE1LF_1RE0RA_1RG1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_13 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD---_1LE0RB_1LF0RA_0LE0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RD---_1RE0LB_1RF0LA_0RE0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_14 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_0RB0RD_1LF0RD_1LG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_0LB0LD_1RF0LD_1RG1RB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_15 : ~halts (TM_from_str "1RB1RD_1RC---_0LC0RD_1RE1RA_1RF1LE_1LF0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RC0LD_1LE1LA_1LF1RE_1RF0RG_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_16 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA---_1LD0RE_0RG1LF_0LF1RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_0RA---_1RD0LE_0LG1RF_0RF1LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_17 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD---_1LD1LA_0RF0RE_0LA0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD---_1RD1RA_0LF0LE_0RA0LG_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_18 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD---_1LA1RA_0RB0RE_1LG0LD_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD---_1RA1LA_0LB0LE_1RG0RD_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_19 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_1LE0LG_0RE1LB_0LE1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RD1LA_1RE0RG_0LE1RB_0RE1RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_20 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0RA1RG_1LB1RD_0LB0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0LA1LG_1RB1LD_0RB0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_21 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1RA0RG_1RF0LG_1RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1LA0LG_1LF0RG_1LB1RB_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_22 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_0RC0LF_0RF1RG_1RC1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_0LC0RF_0LF1LG_1LC1RD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_23 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0RG_0LC1LA_0RC1RF_0RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0LG_0RC1RA_0LC1LF_0LB0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6167_24 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1LD1LA_0RB0RE_1LC0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1RD1RA_0LB0LE_1RC0LG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
