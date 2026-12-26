(* CTL7D_1618.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1618) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_00 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1LB1RD_1LB0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1RB1LD_1RB0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_01 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1LB1RD_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1RB1LD_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_02 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1RB1RE_1LB0RF_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1LB1LE_1RB0LF_0LG1LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_---1LD_1LE1LG_0RA1RF_0LG0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---1RD_1RE1RG_0LA1LF_0RG0LA_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LA0LD_0RE0LC_1RF---_1LG0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RA0RD_0LE0RC_1LF---_1RG0LD_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_0RE1RB_1LF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_0LE1LB_1RF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_0RE1RB_1RF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_0LE1LB_1LF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_07 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD0RA_1RG1RF_1RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD0LA_1LG1LF_1LA1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1618_08 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD0RE_1RA0LF_1RG0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD0LE_1LA0RF_1LG0RB_0LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_09 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD1LA_0RF0RA_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD1RA_0LF0LA_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_10 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RD1LA_0RF1LF_1LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RD0RC_1LD1RA_0LF1RF_1RC1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_11 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LE0LD_0LB0LC_0RF0RG_1LG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RE0RD_0RB0RC_0LF0LG_1RG---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_12 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LE0LD_0LB0LC_1RE0RF_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RE0RD_0RB0RC_1LE0LF_1LG0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_13 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA0LD_0RA0LC_---0RF_1RG1RF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LA0RD_0LA0RC_---0LF_1LG1LF_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1618_14 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA1RD_1RG0LB_---0RF_1LA0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LA1LD_1LG0RB_---0LF_1RA0LG_0LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_15 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1LA1RA_0RG1RF_0RC1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1RA1LA_0LG1LF_0LC1LD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_16 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RE1LD_1RE0LG_1LD1RF_0RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LE1RD_1LE0RG_1RD1LF_0LA1LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_17 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RA1LE_1LF0RC_---0RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LA1RE_1RF0LC_---0LG_1LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_18 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RA1RF_0LE1RD_0RG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LA1LF_0RE1LD_0LG1LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_19 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RA1RF_0RA1RD_0RG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LA1LF_0LA1LD_0LG1LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_20 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_1LE---_0RA1RF_0RB1RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_1RE---_0LA1LF_0LB1LG_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_21 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_1RE---_0RA1RF_0RB1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_1LE---_0LA1LF_0LB1LG_0RG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_22 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_1RE---_0RA1RF_0RB1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_1LE---_0LA1LF_0LB1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_23 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LE0LD_1LC0RB_1RF0RG_---0RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RE0RD_1RC0LB_1LF0LG_---0LA_1RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1618_24 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LE0LD_1LC0RB_1RF0RG_---0RA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RE0RD_1RC0LB_1LF0LG_---0LA_1RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
