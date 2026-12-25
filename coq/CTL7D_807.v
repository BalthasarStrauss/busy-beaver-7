(* CTL7D_807.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 807) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_01 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_02 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_03 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RG_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LG_0LA1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_04 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_05 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_06 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD1RF_1LE1LD_1RF0RF_---1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD1LF_1RE1RD_1LF0LF_---1RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_07 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE0RE_1LF0RA_1RB0LD_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE0LE_1RF0LA_1LB0RD_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_08 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE0RG_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE0LG_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_09 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE0RG_1LF0RD_1LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE0LG_1RF0LD_1RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_10 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE1LD_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE1RD_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_11 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0RF_1LD1RE_0RA1LB_---1RA_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0LF_1RD1LE_0LA1RB_---1LA_1RG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_12 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1RA_0RE1RD_1LE1RF_---1LC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1LA_0LE1LD_1RE1LF_---1RC_1RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_13 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1RE_1LD1LB_1RB0RF_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1LE_1RD1RB_1LB0LF_0LA0LD_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_14 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RD_1RE1LB_1RA0RF_---0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LD_1LE1RB_1LA0LF_---0LG_1RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_15 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RF_1LE1LE_1RA1LF_1RB0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LF_1RE1RE_1LA1RF_1LB0RD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_16 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RF_1RC1LE_1LG0LF_1RD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LF_1LC1RE_1RG0RF_1LD1LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_17 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1LG_1LG1LE_---1LF_1LB1RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1RG_1RG1RE_---1RF_1RB1LF_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_18 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RA_1LE0LD_0LF0LE_1RF1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LA_1RE0RD_0RF0RE_1LF1RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_19 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RA_1RE0LD_1RF---_1LB0RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LA_1LE0RD_1LF---_1RB0LB_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_20 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_0RE1LE_0RF0LF_1RB1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LE_0LE1RE_0LF0RF_1LB1LA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_807_21 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD1RF_0LE1LD_0RB1LG_---0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD1LF_0RE1RD_0LB1RG_---0LA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_22 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0LF_1RE0RD_1LC0RA_1RA1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD0RF_1LE0LD_1RC0LA_1LA1RB_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_23 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD1LA_0LE0RE_1LF1RE_---1LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD1RA_0RE0LE_1RF1LE_---1RB_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_807_24 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LB_0RE---_1RF0LF_1LG0RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0LD0RB_0LE---_1LF0RF_1RG0LA_1RB1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
