(* CTL7D_1819.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1819) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_0LC0LB_1RF0RG_0RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LE0RD_0RC0RB_1LF0LG_0LA0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1RG0LE_0LF0LE_1LD1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1LG0RE_0RF0RE_1RD1RF_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_02 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1LB_1RF1LE_1RA1RC_0RE1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1RB_1LF1RE_1LA1LC_0LE1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_03 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0LG_1LE1LD_1RF0LC_---1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1RD0RG_1RE1RD_1LF0RC_---1LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_04 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LC0RD_1RA0LE_1LD0LF_0LG1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RC0LD_1LA0RE_1RD0RF_0RG1RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_05 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0RB_---1RE_0RF0RA_1LG0RB_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0LB_---1LE_0LF0LA_1RG0LB_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_06 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RF_1RA0LE_1LD0LD_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LF_1LA0RE_1RD0RD_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_07 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_1RF0LE_1LG1LD_0LF0RA_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD---_1LF0RE_1RG1RD_0RF0LA_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_08 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0RB_0LE0LC_1RF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0LB_0RE0RC_1LF0RG_0LA0RF_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_09 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_1RA0LE_1LD0LD_0LD0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LF_1LA0RE_1RD0RD_0RD0LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_10 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RE1LD_1RA1LF_1RD0RB_---1LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LE1RD_1LA1RF_1LD0LB_---1RG_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD0LD_1LE1LF_1RA1LB_1LD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1RD0RD_1RE1RF_1LA1RB_1RD0RG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1819_12 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RF_0RD0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LF_0LD0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1819_13 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0LF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_14 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RG0RD_1LE---_0LF0LF_0LC0LE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1LG0LD_1RE---_0RF0RF_0RC0RE_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1819_15 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1LE_1LB0LD_1RF1RG_1RA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD1RE_1RB0RD_1LF1LG_1LA0LF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_16 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0RB_1RE0LF_0LD1LE_1RA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD0LB_1LE0RF_0RD1RE_1LA0RB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_17 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD0LC_1LE1LF_1RA0LD_0LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD0RC_1RE1RF_1LA0RD_0RG0LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_18 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD---_1LE0LB_1RF1LA_0RA1RG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD---_1RE0RB_1LF1RA_0LA1LG_1RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_19 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RF_1LE0LC_1RA0LD_0RG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD1LF_1RE0RC_1LA0RD_0LG---_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_20 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD0LE_1LE0LF_1RA0LD_1RB1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD0RE_1RE0RF_1LA0RD_1LB1RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_21 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LG_1RE---_1RA0RF_1LE0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD0RG_1LE---_1LA0LF_1RE0LC_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_22 : ~halts (TM_from_str "1RB0RE_1LC---_1LE1RD_0RC1LA_1LF1LF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE1LD_0LC1RA_1RF1RF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_23 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1RD_0RC1LA_0LF1LE_1RD0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RG1LD_0LC1RA_0RF1RE_1LD0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1819_24 : ~halts (TM_from_str "1RB0RE_1LC0LA_0RD0LB_1RG1RE_1LF0RD_1LB0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0LD0RB_1LG1LE_1RF0LD_1RB0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
