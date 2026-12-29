(* CTL7D_6523.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6523) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD1LC_1RE0LD_1RA---_0LB1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD1RC_1LE0RD_1LA---_0RB1LG_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_01 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD1LA_0LF0RE_1RC0RB_0LB1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD1RA_0RF0LE_1LC0LB_0RB1RB_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_02 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD1RE_1LC1RB_1RF1LE_---1RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD1LE_1RC1LB_1LF1RE_---1LG_1LD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RG_1LF0RE_1LA1RD_0RC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LG_1RF0LE_1RA1LD_0LC0RD_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_0LF0LE_1LD0LD_1RD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LA_0RF0RE_1RD0RD_1LD1LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_05 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD0RF_0LD1LE_0LA0LE_1RG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RA_1RD0LF_0RD1RE_0RA0RE_1LG---_0LG1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_06 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LC1LA_1LF0RE_1RA---_0LG0LD_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RC1RA_1RF0LE_1LA---_0RG0RD_1RE0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1LC0LF_---0LB_0RA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1RC0RF_---0RB_0LA0RG_0LF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1LC0LF_---0LB_0RA0LG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1RC0RF_---0RB_0LA0RG_0LF0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_09 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD0RF_0RE1LD_0RB1LC_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD0LF_0LE1RD_0LB1RC_1LG0RA_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_10 : ~halts (TM_from_str "1RB0RC_0LB1LC_0LD1RD_0RE0LF_1RF0LG_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_0RD1LD_0LE0RF_1LF0RG_1RD1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_11 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LD1LB_1RE0LE_1LA0LD_0RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1RD1RB_1LE0RE_1RA0RD_0LG---_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_12 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0RF_1LF---_0RB1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0LF_1RF---_0LB1RG_0RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RD0LB_1LF1RE_1RA0RF_1LC0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_0LD0RB_1RF1LE_1LA0LF_1RC0RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_14 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RD1RA_1RE0LF_1RF---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LD1LA_1LE0RF_1LF---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_15 : ~halts (TM_from_str "1RB0RC_1RC0RD_0LD0LC_1RF1RE_1LC---_1RG1LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_0RD0RC_1LF1LE_1RC---_1LG1RF_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_16 : ~halts (TM_from_str "1RB0RD_0LC0LE_1LD1RC_1RA0LB_1LE0RF_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RE_1RD1LC_1LA0RB_1RE0LF_1LG1RC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6523_17 : ~halts (TM_from_str "1RB0RD_0RC0RE_0LD1LF_1LA1LC_1RA0RE_1LC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_0RD1RF_1RA1RC_1LA0LE_1RC0RG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_18 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LD0LB_1LE1RB_1RF0RG_---1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RD0RB_1RE1LB_1LF0LG_---1LG_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_19 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC0LG_0LB1LF_0LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LC0RG_0RB1RF_0RG0LA_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_20 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LA0LE_1LF0LG_1RE0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LF_1RA0RE_1RF0RG_1LE0RE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_21 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0LE_0RF0LE_1RF0LC_1RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0RE_0LF0RE_1LF0RC_1LA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_22 : ~halts (TM_from_str "1RB0RE_0RC0RG_0RD1RB_1LE0LA_0LF0LD_1LA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_0LD1LB_1RE0RA_0RF0RD_1RA0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_23 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RA0RD_---1LB_1RF0LF_1LG1RC_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LA0LD_---1RB_1LF0RF_1RG1LC_0RB0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6523_24 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_0RE1RF_0LB1RD_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_0LE1LF_0RB1LD_0LB0RA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
