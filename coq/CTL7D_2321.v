(* CTL7D_2321.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2321) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_00 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE1RD_0LA1LE_1RD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LA_0RE1LD_0RA1RE_1LD0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RD_1RE---_0LA0RA_1LA1LF_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LD_1LE---_0RA0LA_1RA1RF_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1RE1RA_1LC0LB_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RA_1LE1LA_1RC0RB_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_03 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD0RA_1RE0LD_1LF1RG_0LD0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD0LA_1LE0RD_1RF1LG_0RD0RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RC_1LB0RE_1LB0LA_0LG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1LC_1RB0LE_1RB0RA_0RG1LC_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2321_05 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0RE_0LB---_1LF0LA_1RG1LA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0LE_0RB---_1RF0RA_1LG1RA_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_06 : ~halts (TM_from_str "1RB0LF_1LC---_1LG0LD_1RE0RF_1RC1LA_1RE0LE_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RG0RD_1LE0LF_1LC1RA_1LE0RE_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_07 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD1RC_1RE---_1LF1RB_0LG1LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD1LC_1LE---_1RF1LB_0RG1RE_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_08 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_1LC0RD_0LG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_1RC0LD_0RG0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_09 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LG1LD_0RB1LA_0RF---_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RG1RD_0LB1RA_0LF---_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LG1LD_1LE0LF_1LF1RE_1LA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RG1RD_1RE0RF_1RF1LE_1RA1RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD1LD_0LE0RA_0RC0LG_1LE---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD1RD_0RE0LA_0LC0RG_1RE---_1RA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0LA1RE_0RD0RB_1LG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0RA1LE_0LD0LB_1RG---_0RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0RD_1LF1RE_1RF1RC_1LA1LE_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0LD_1RF1LE_1LF1LC_1RA1RE_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_14 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LD0LC_1RD0RE_1LF1RE_1LG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_0RD0RC_1LD0LE_1RF1LE_1RG1RB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_15 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LC_0RE---_1LF1RE_1RG1LB_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD0RC_0LE---_1RF1LE_1LG1RB_0LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_16 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0RD_0RB1LE_1LD0LG_1RD1LA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_---0LD_0LB1RE_1RD0RG_1LD1RA_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_17 : ~halts (TM_from_str "1RB0LF_1LC1RD_---0LD_0RE0LA_1LD1RE_0LG1RD_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---0RD_0LE0RA_1RD1LE_0RG1LD_0LD0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_18 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_1LB0RE_1LB1RE_0LG0LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_1RB0LE_1RB1LE_0RG0RC_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_1LB0RE_1LB1RE_0LG0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_1RB0LE_1RB1LE_0RG0RC_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_20 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0LC_1RE0LD_1RB0RA_1RF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RD0RC_1LE0RD_1LB0LA_1LF0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_21 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RF_1LE1RG_0LF1LF_1RA0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LF_1RE1LG_0RF1RF_1LA0RE_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_22 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE0LF_1RC0LD_0LD0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE0RF_1LC0RD_0RD0LB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2321_23 : ~halts (TM_from_str "1RB0LF_1RC0LB_1LD1RC_0RC0LE_1RD1RF_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1RD1LC_0LC0RE_1LD1LF_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2321_24 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD0RD_1LE1RC_0LA1LB_0LE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD0LD_1RE1LC_0RA1RB_0RE0RG_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
