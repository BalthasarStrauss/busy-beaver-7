(* CTL7D_5190.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5190) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_00 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_1RE0LG_0RF---_1RA0LC_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1LE0RD_1LE0RG_0LF---_1LA0RC_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF0LD_1LE1LG_1RB1LF_0LA0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF0RD_1RE1RG_1LB1RF_0RA0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5190_02 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LF1LD_0RE1RG_---1LB_1RF1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_0RF1RD_0LE1LG_---1RB_1LF1RA_1RC0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RF0RA_1LE0RC_1LF1LD_0LA0LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LF0LA_1RE0LC_1RF1RD_0RA0RG_0RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RF1LD_0RE0LF_1RB1LB_0LG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LF1RD_0LE0RF_1LB1RB_0RG1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_0RE1RF_1LB0LE_0RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RD_0LE1LF_1RB0RE_0LC0RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5190_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1LE0LF_0RA1RG_---1RE_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1RE0RF_0LA1LG_---1LE_0LE1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5190_07 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_1RE0RA_0RA1RF_0RE0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RB_1LE0LA_0LA1LF_0LE0RA_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_08 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE1LD_0RA1LC_1RF1LG_1RB0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE1RD_0LA1RC_1LF1RG_1LB0LF_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_09 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_0LD1RF_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_0RD1LF_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_10 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RE1LD_0LB1RB_---0RF_0RG0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LE1RD_0RB1LB_---0LF_0LG0RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_11 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB1LF_0RD1RF_0RC---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1RB1RF_0LD1LF_0LC---_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5190_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE0LG_1LF1RE_1RG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE0RG_1RF1LE_1LG0RB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB0LD_1RG1RF_0RC---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0LA0RD_1RB0RD_1LG1LF_0LC---_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RD1LF_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LD1RF_0LC1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1LG1RF_0RC---_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1RG1LF_0LC---_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_16 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_17 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LG_1LF1RF_0RC1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RG_1RF1LF_0LC1LB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_18 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LE_0RG1RF_0RC---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RE_0LG1LF_0LC---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_19 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0LG1RF_0RC---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0RG1LF_0LC---_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_20 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RD0LF_0RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LD0RF_0LC1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RD1LF_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LD1RF_0LC1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1LF1RF_0RC1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1RF1LF_0LC1LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1LG1RF_0RC---_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1RG1LF_0LC---_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5190_24 : ~halts (TM_from_str "1RB1RE_1LC0RE_---1LD_1RB0LF_1RB1LF_1RG1LB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---1RD_1LB0RF_1LB1RF_1LG1RB_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
