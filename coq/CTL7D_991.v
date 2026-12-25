(* CTL7D_991.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 991) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LC_1LA0LE_0RG0LD_1LG1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RC_1RA0RE_0LG0RD_1RG1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LG_0RE0LD_0LF---_1LA1RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RG_0LE0RD_0RF---_1RA1LF_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LG_1LE1LA_0RF0RG_0LB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RG_1RE1RA_0LF0LG_0RB1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_991_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RB_0LF1LE_---0RA_1LG0RC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1LB_0RF1RE_---0LA_1RG0LC_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_991_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RB_0LF1LE_---0RA_1LG0RC_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1LB_0RF1RE_---0LA_1RG0LC_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_991_05 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RB_0LF1LE_---1LD_1LG0RC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1LB_0RF1RE_---1RD_1RG0LC_1LG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_991_06 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1LF1LE_0LD1LD_1LA0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LF_1RF1RE_0RD1RD_1RA0LA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_07 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD0LF_1LE---_1LF0LF_1RA0LE_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0LD0RF_1RE---_1RF0RF_1LA0RE_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_08 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD1RE_1LE0LF_0LF0LD_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0LD1LE_1RE0RF_0RF0RD_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LF_1RE0LD_1LF---_0RF1LA_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RF_1LE0RD_1RF---_0LF1RA_1RF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LG_1RE1LE_1LA0LF_1LE1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RG_1LE1RE_1RA0RF_1RE1LB_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_11 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1RE_1LB1LD_1LG0RF_1RA1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1LE_1RB1RD_1RG0LF_1LA1RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_12 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0LC0LD_1RF1LA_0LG---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RE_0RC0RD_1LF1RA_0RG---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_13 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0LC0LD_1RF1LA_1LE---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RE_0RC0RD_1LF1RA_1RE---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_14 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0LC0LD_1RF1LA_1LE1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RE_0RC0RD_1LF1RA_1RE1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_15 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0LD_1LE0LB_0RF---_1LA1RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0RD_1RE0RB_0LF---_1RA1LG_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_16 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0LD_1RE0LB_0RF1RA_0RG---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0RD_1LE0RB_0LF1LA_0LG---_1RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_17 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0LF_1RE---_0RF1RA_0RG0LB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0RF_1LE---_0LF1LA_0LG0RB_1RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_18 : ~halts (TM_from_str "1RB1LC_1RC1LB_1RD0LC_0LA0RE_1RF---_1LG0RC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1LD0RC_0RA0LE_1LF---_1RG0LC_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_19 : ~halts (TM_from_str "1RB1LC_1RC1LB_1RD0LE_1LB1RF_0LG0LA_0RC1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1LD0RE_1RB1LF_0RG0RA_0LC1LD_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_20 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD0RF_0LA1LE_1RA0LB_0RG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD0LF_0RA1RE_1LA0RB_0LG1LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_21 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD0RF_0LA1LE_1RA0LB_0RG1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD0LF_0RA1RE_1LA0RB_0LG1LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_22 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD0RF_0LA1LE_1RA0LB_1RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD0LF_0RA1RE_1LA0RB_1LG1LE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_991_23 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD0RF_0LA1LE_1RA0LB_1RG1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_1RD0LF_0RA1RE_1LA0RB_1LG1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_991_24 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LA1RD_0RG0LA_0RA1RF_1RE0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RA1LD_0LG0RA_0LA1LF_1LE0LE_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
