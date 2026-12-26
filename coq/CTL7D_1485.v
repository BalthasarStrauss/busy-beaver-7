(* CTL7D_1485.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1485) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_00 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LG1RD_0RC1LE_---0LF_1RD0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1RG1LD_0LC1RE_---0RF_1LD0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_01 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RD1RA_1LE0RF_0LB0LE_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LD1LA_1RE0LF_0RB0RE_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1485_02 : ~halts (TM_from_str "1RB1RC_1LC1RA_0LD0RD_1RF0LE_0RB1LD_0LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0RD0LD_1LF0RE_0LB1RD_0RB0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1485_03 : ~halts (TM_from_str "1RB1RC_1LC1RA_0LD0RD_1RF0LE_0RB1LD_1RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0RD0LD_1LF0RE_0LB1RD_1LB0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1485_04 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RE1LD_1RB0LD_0RF1RG_1LD0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0LE1RD_1LB0RD_0LF1LG_1RD0LC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_05 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RB0LD_1LE1LG_0LF0LE_1RF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LB0RD_1RE1RG_0RF0RE_1LF0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_06 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0RE1LG_1LB1LC_---0RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_0LE1RG_1RB1RC_---0LA_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_07 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0RE1LG_1LB1LC_---0RA_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_0LE1RG_1RB1RC_---0LA_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_08 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_1RE1LG_1LE1LC_---0RA_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_1LE1RG_1RE1RC_---0LA_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_09 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_1RE1LG_1LE1LC_---0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_1LE1RG_1RE1RC_---0LA_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1485_10 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RG0RD_1LE1RD_0LE0LF_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LG0LD_1RE1LD_0RE0RF_1RA0RB_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_11 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RG1LD_0RE0LD_1LB1LF_1LE0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LG1RD_0LE0RD_1RB1RF_1RE0LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_12 : ~halts (TM_from_str "1RB1RC_1LC1RB_---1LD_0LE0RF_1LF1LA_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_---1RD_0RE0LF_1RF1RA_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_13 : ~halts (TM_from_str "1RB1RC_1LC1RB_0LF0LD_1RE1LD_1RD0RA_---0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_0RF0RD_1LE1RD_1LD0LA_---0RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_14 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RF0LD_1LE0LG_0LB0RB_0RA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_0LF0RD_1RE0RG_0RB0LB_0LA1RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_15 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RF0LD_1LE0LG_0LB0RB_0RA1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_0LF0RD_1RE0RG_0RB0LB_0LA1LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_16 : ~halts (TM_from_str "1RB1RC_1LC1RC_1LD0RA_1LE1LC_1RA0LF_0LG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1RD0LA_1RE1RC_1LA0RF_0RG---_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_17 : ~halts (TM_from_str "1RB1RC_1LC1RC_1LE1RD_0RE0RB_---0LF_1RG0LA_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1RE1LD_0LE0LB_---0RF_1LG0RA_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_18 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RD0LD_0RE0LF_1RA1RG_1LB0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LD0RD_0LE0RF_1LA1LG_1RB0LE_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1485_19 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RE0RD_1LA1LE_0RF0LD_1RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LE0LD_1RA1RE_0LF0RD_1LB1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_20 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RF0LD_1LA0LE_0LB1LD_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_0LF0RD_1RA0RE_0RB1RD_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_21 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LE1LD_1RA0RB_0LA0LF_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RE1RD_1LA0LB_0RA0RF_0RD0RG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_22 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LF0LD_1RE0RF_0LF0RG_1RA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RF0RD_1LE0LF_0RF0LG_1LA1RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_23 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LF0LD_1RE0RF_0LF1RG_1RA1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RF0RD_1LE0LF_0RF1LG_1LA1RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1485_24 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LF1RD_0RB0LE_---0RC_0LG0LA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LD_1RF1LD_0LB0RE_---0LC_0RG0RA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
