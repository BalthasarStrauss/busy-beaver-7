(* CTL7D_6708.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6708) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LE_0RC1LC_0LF---_1LG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1RE_0LC1RC_0RF---_1RG1RD_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_01 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0RE_1LC0LG_1RG0LF_1LE0LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1LD0LE_1RC0RG_1LG0RF_1RE0RF_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_02 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RD_0RA0RE_---1RF_1LG0LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LD_0LA0LE_---1LF_1RG0RF_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_03 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RD_0RA0RE_---1RF_1LG0LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD1LD_0LA0LE_---1LF_1RG0RF_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_04 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RE_---0RE_0RA1RF_1LG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD1LE_---0LE_0LA1LF_1RG0RG_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_05 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_0LF0LE_1LD0LD_1RG1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LA_0RF0RE_1RD0RD_1LG1LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_06 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RD0LD_0RE1RE_1LF0RG_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LD0RD_0LE1LE_1RF0LG_1RA0RF_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_07 : ~halts (TM_from_str "1RB0RB_0RC0RG_0LD1LE_1RE1RA_1LF---_1LG0LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0RD1RE_1LE1LA_1RF---_1RG0RA_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD0LB_0RA0LD_1RF0LG_1RA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD0RB_0LA0RD_1LF0RG_1LA0LD_1RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_09 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RF0LD_1LE---_1LB0LD_0LF0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LF0RD_1RE---_1RB0RD_0RF0LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_10 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1LE---_1LF1RE_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1RE---_1RF1LE_1RB0RF_1RA0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_11 : ~halts (TM_from_str "1RB0RC_0LC0RF_0RG1LD_0LE0RA_1RA0LD_1LF1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_0LG1RD_0RE0LA_1LA0RD_1RF1LD_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_12 : ~halts (TM_from_str "1RB0RC_0RC1RB_1RD1RA_1RE0LF_1LF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1LD1LA_1LE0RF_1RF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_13 : ~halts (TM_from_str "1RB0RC_0RC1RB_1RD1RA_1RE0LF_1RF---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1LD1LA_1LE0RF_1LF---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_14 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1RD_1LD1LE_1LC0LC_0LE1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LF1LD_1RD1RE_1RC0RC_0RE1LG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_15 : ~halts (TM_from_str "1RB0RC_1LA0LD_0RE1LB_---1LC_0RF1RE_1LG0RG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_0LE1RB_---1RC_0LF1LE_1RG0LG_1RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_16 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RD0LD_1LC1LE_0RC0RF_---1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LD0RD_1RC1RE_0LC0LF_---1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_17 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LE0LD_1LC0RB_0RF0LD_1RD0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RG_0RE0RD_1RC0LB_0LF0RD_1LD0LA_---1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_18 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1RD_1LD1LE_1LC0LC_0LB1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LF1LD_1RD1RE_1RC0RC_0RB1LG_1LA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_19 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD1RA_1LE0RD_1LA1LF_1LG---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD1LA_1RE0LD_1RA1RF_1RG---_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_20 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RD0LB_1LC1LE_0RA0RF_---1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LD0RB_1RC1RE_0LA0LF_---1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_21 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RB0RD_1RG0LE_1LF---_0LB1RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LB0LD_1LG0RE_1RF---_0RB1LA_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_22 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LB0LE_0RE1LA_1LF0RG_1LB0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LD_1RB0RE_0LE1RA_1RF0LG_1RB0RC_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6708_23 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD0RA_1RB1LE_0RF0LB_---1LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_0RD0LA_1LB1RE_0LF0RB_---1RC_1RE0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6708_24 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RE_1RE0LG_0LF1LE_0LA1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LE_1LE0RG_0RF1RE_0RA1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
