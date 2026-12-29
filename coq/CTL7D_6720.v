(* CTL7D_6720.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6720) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_00 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RC0LD_0LE1LA_1RF---_0RF1RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LC0RD_0RE1RA_1LF---_0LF1LG_1RG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_01 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RE0LD_0LC1LA_0RE1RF_1LD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LE0RD_0RC1RA_0LE1LF_1RD0LG_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_02 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RG0LD_1LE1LA_0RF---_1LD0LC_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LG0RD_1RE1RA_0LF---_1RD0RC_0LG1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_03 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LE0LC_1RF1LA_0RG0LB_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RE0RC_1LF1RA_0LG0RB_0LG1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_04 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LE0LD_1RE---_1RF1LA_0LG0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RE0RD_1LE---_1LF1RA_0RG0LG_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_05 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0LD_0RE---_1LA1RF_0RF0RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0RD_0LE---_1RA1LF_0LF0LB_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_06 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RB0LD_1LC---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LB0RD_1RC---_1LF1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RF0LD_0LE---_1RC1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LF0RD_0RE---_1LC1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_0LC1LE_0LF0RD_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0LD_0RC1RE_0RF0LD_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_0LE0LD_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_0RE0RD_0RF1RA_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LG0LD_1RE---_1RF1LA_0LG0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RG0RD_1LE---_1LF1RA_0RG0LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF1LD_0RB---_0LC1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF1RD_0LB---_0RC1RA_0LF1LG_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF1RD_---1LB_0LC1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF1LD_---1RB_0RC1RA_0LF1LG_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_13 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE1LD_1RE---_1RG0RB_0RG1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE1RD_1LE---_1LG0LB_0LG1RA_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_14 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE1LD_1RE1LG_1LF0RB_1RC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE1RD_1LE1RG_1RF0LB_1LC1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_15 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_0LD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_0RD0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_16 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LF0LD_1LE0LD_0RB---_1RG1LA_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RF0RD_1RE0RD_0LB---_1LG1RA_0LG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_17 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LF0LD_1RE---_0RE0RB_1RC1LA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RF0RD_1LE---_0LE0LB_1LC1RA_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_18 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG1LD_1RE---_1RF1RF_1LF0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG1RD_1LE---_1LF1LF_1RF0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_19 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_0LE---_1RD1RF_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_0RE---_1LD1LF_0LF0LB_0RD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_20 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_0LE1LA_1RF---_0RF0RB_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_0RE1RA_1LF---_0LF0LB_0RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LB0LD_0LE0LD_1RF---_0RF1RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RB0RD_0RE0RD_1LF---_0LF1LC_1RA1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_22 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LD0LD_1RE0RG_1RF---_1LF0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RD0RD_1LE0LG_1LF---_1RF0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6720_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LE1LD_1RE---_0LG1RF_1LF0RE_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RE1RD_1LE---_0RG1LF_1RF0LE_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6720_24 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_---0RE_0RE1RF_1LG0LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LD0RB_---0LE_0LE1LF_1RG0RF_1LD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
