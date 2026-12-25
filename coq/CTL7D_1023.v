(* CTL7D_1023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1023) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LA_0RE---_1RA1RF_1LB0RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RA_0LE---_1LA1LF_1RB0LA_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB---_1RC1RF_0RB0LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB---_1LC1LF_0LB0RG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LA_1RE0LA_0RA1RF_0RG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RA_1LE0RA_0LA1LF_0LG---_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1023_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_0RE1RF_1RB0LF_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_0LE1LF_1LB0RF_1LD1LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1023_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RG_---1RF_1RC1LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LG_---1LF_1LC1RD_0LF1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LF_0RE---_0RG1RB_1LG0LA_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RF_0LE---_0LG1LB_1RG0RA_0LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB---_0RG0LF_1RC0RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB---_0LG0RF_1LC0LA_0LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0RF_1LA0LD_0RB1RC_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0LF_1RA0RD_0LB1LC_0RA1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1023_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RA1RD_0RF1RG_0RA1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RA_1LA1LD_0LF1LG_0LA1LC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RG_1LB0RF_1RD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LG_1RB0LF_1LD1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LD_1RE0LC_0RB0RD_1RG---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RD_1LE0RC_0LB0LD_1LG---_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LD_1RE0LF_1RA0RD_1LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1RD_1LE0RF_1LA0LD_1RA0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_12 : ~halts (TM_from_str "1RB0LC_1LC0LB_0LA0LD_1RE0RA_0RF---_1RG0RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_0RA0RD_1LE0LA_0LF---_1LG0LD_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_13 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RD1LA_1RG1RE_1LF0RF_1RA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LD1RA_1LG1LE_1RF0LF_1LA0LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RA0LD_0RE1LG_1LF0LG_0RB---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LA0RD_0LE1RG_1RF0RG_0LB---_0RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1023_15 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LG0LD_1RE0LG_1RF---_1RC0RE_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1RG0RD_1LE0RG_1LF---_1LC0LE_0RA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LC_1RA1LD_1RF0LD_1RD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RC_1LA1RD_1LF0RD_1LD1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE0LD_1LE1LC_1RB1LG_1RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE0RD_1RE1RC_1LB1RG_1LB0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1023_18 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE1LD_1LC0LC_1RF1LG_1RA1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE1RD_1RC0RC_1LF1RG_1LA1LE_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_19 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG0LD_1LE1RF_1LA1LB_0RD0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LG0RD_1RE1LF_1RA1RB_0LD0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_20 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG1LD_1LE1LA_1RF0LE_1RF0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LG1RD_1RE1RA_1LF0RE_1LF0LB_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LF1LD_1LA0LE_---1RD_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RF1RD_1RA0RE_---1LD_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_22 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1RB1LC_0RG0RF_1LC1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1LB1RC_0LG0LF_1RC1LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA0LD_1LE1RE_1RF0RC_1LA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA0RD_1RE1LE_1LF0LC_1RA0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1023_24 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG1LD_1RE0LA_0LB0RF_1LA1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG1RD_1LE0RA_0RB0LF_1RA1LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
