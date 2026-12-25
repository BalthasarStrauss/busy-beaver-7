(* CTL7D_650.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 650) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LB_1RB1RE_0LA1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RB_1LB1LE_0RA1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LB_1RB1RE_0LE1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1LA0RB_1LB1LE_0RE1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1LE0RF_1RA1RE_1RG---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1RE0LF_1LA1LE_1LG---_0RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_650_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1LB_1RE1LF_1RA0LB_1RE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD1RB_1LE1RF_1LA0RB_1LE0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA1RE_1LF1LB_1RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LA1LE_1RF1RB_1LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LB_0RA0LG_1RD1LA_0RA0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RB_0LA0RG_1LD1RA_0LA0LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RA1LE_0RG0LD_1LF0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LA1RE_0LG0RD_1RF0LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RE1LG_1LE0LB_1RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LE1RG_1RE0RB_1LF0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0LB0RG_0LD0RD_0LC---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_0RB0LG_0RD0LD_0RC---_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LB1LF_0RA0RB_0RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_1RB1RF_0LA0LB_0LC0RG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_650_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_0LA1RE_0RD0RF_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LD0RB_0RA1LE_0LD0LF_0RD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_650_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_0LA1RE_0RD1LA_0LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LD0RB_0RA1LE_0LD1RA_0RD0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_650_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_0LA1RE_0RD1LA_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LD0RB_0RA1LE_0LD1RA_0RD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD1LB_0LC1LE_0LD1RA_1RG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LD1RB_0RC1RE_0RD1LA_1LG1RD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_---1LD_0RE1LB_1LF0LE_1LA0LD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---1RD_0LE1RB_1RF0RE_1RA0RD_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_15 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD1LC_1LE0RF_1RA0LB_0RE---_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD1RC_1RE0LF_1LA0RB_0LE---_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_16 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD1LD_1RA0LF_1RD0RF_1LD1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD1RD_1LA0RF_1LD0LF_1RD1RC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_17 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE0LF_1RA0LD_1LD0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD0RD_1RE0RF_1LA0RD_1RD0LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_18 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE0LF_1RA0LD_1LD1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD0RD_1RE0RF_1LA0RD_1RD1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_19 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD1LC_1LE0LD_1LF0LB_1RF0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD1RC_1RE0RD_1RF0RB_1LF0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_20 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_0LB0RB_1LF1RA_0LB0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LE0RD_0RB0LB_1RF1LA_0RB0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_21 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE1LD_1LB0LC_0LA1RF_1RA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LE1RD_1RB0RC_0RA1LF_1LA0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_650_22 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_0LE0LA_1LF0RA_1RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_0RE0RA_1RF0LA_1LG---_1LD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_650_23 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1RA0LD_1RE1RF_0RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_1LA0RD_1LE1LF_0LD1LC_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_650_24 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1RA0LD_1RE1RF_0RD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_1LA0RD_1LE1LF_0LD1LG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
