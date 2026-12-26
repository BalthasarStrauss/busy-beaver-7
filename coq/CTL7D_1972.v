(* CTL7D_1972.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1972) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LC_1LD0RE_1RF0LF_1LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RC_1RD0LE_1LF0RF_1RC0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_01 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LC_1LE0RE_1RF0RB_1LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RC_1RE0LE_1LF0LB_1RC0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_02 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA0LF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_04 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA0LF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_05 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_0RE0RF_1RF1LE_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_0LE0LF_1LF1RE_0RA0RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_06 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB1RC_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_07 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB1RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_08 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_1RE0RF_1LB1LC_0LA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_1LE0LF_1RB1RC_0RA0RD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_09 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RF_0LE0RB_1RA1LD_1LD0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LF_0RE0LB_1LA1RD_1RD0LE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_10 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_11 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LF_1LD1RE_0RA1LF_1LC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RF_1RD1LE_0LA1RF_1RC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_12 : ~halts (TM_from_str "1RB1RG_0RC0LG_0RD0LA_1LE1LB_1LF---_1LB0LC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RG_0LD0RA_1RE1RB_1RF---_1RB0RC_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_13 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RG_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1LD_1LE1LG_1LA0LF_1LG---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD1RD_1RE1RG_1RA0RF_1RG---_1RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1972_15 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1LD_1LE1LG_1LA0LF_1RC---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD1RD_1RE1RG_1RA0RF_1LC---_1RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_16 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD---_0LE0RD_1LD1LF_1LA0LD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0LD---_0RE0LD_1RD1RF_1RA0RD_0LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_17 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD---_0LE0RD_1LD1LF_1LA0LD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0LD---_0RE0LD_1RD1RF_1RA0RD_0LF0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_18 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD---_0LE0RD_1LD1LF_1LA0LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0LD---_0RE0LD_1RD1RF_1RA0RD_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_19 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE0RE_1RB0LF_1LE0LE_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE0LE_1LB0RF_1RE0RE_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_20 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE0RG_1RB0LF_1RC0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE0LG_1LB0RF_1LC0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_21 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE1LA_0RB0LF_1LE0LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE1RA_0LB0RF_1RE0RG_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_22 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RC_0LE---_0LC1LF_1LA0LD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LC_0RE---_0RC1RF_1RA0RD_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_23 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RC_0LE---_0LC1LF_1LA0LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LC_0RE---_0RC1RF_1RA0RD_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1972_24 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RE_1LE0LG_0RF0LD_---1LA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LE_1RE0RG_0LF0RD_---1RA_1RC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
