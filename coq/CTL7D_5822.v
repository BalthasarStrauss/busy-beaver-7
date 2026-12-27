(* CTL7D_5822.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5822) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LD_1RE1LB_---0RC_0RG1LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RD_1LE1RB_---0LC_0LG1RF_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_01 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LA1LC_1RA1RE_1LE0LF_1RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RA1RC_1LA1LE_1RE0RF_1LG1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LC1RA_1LD0RE_1RF0RB_0RD---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RC1LA_1RD0LE_1LF0LB_0LD---_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RF0LD_0LE0RD_1LC0LG_1RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LF0RD_0RE0LD_1RC0RG_1LA1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_04 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD0LC_1LE0RF_0RD0LG_0RB---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD0RC_1RE0LF_0LD0RG_0LB---_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_05 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD1RF_1LE1RA_1LE1LB_0RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD1LF_1RE1LA_1RE1RB_0LG1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_06 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RB_0RC1LE_0LD0LF_1LB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1LB_0LC1RE_0RD0RF_1RB0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_07 : ~halts (TM_from_str "1RB1RD_1RC0LG_1RD1RA_1RE0RB_1RF---_0LB1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1LD1LA_1LE0LB_1LF---_0RB1RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RB1LE_1LA0LF_0RA1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD---_1LB1RE_1RA0RF_0LA1RD_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_09 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD1RF_1LE1RA_---1LF_1LG0RC_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD1LF_1RE1LA_---1RF_1RG0LC_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5822_10 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1LC_0RE0LC_1RF0RA_---1RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1RC_0LE0RC_1LF0LA_---1LG_0RE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_11 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0RE1LF_1RA0RD_0LG0RD_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0LE1RF_1LA0LD_0RG0LD_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_12 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RB1LD_0LE---_1LF0RA_1LC0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0LB1RD_0RE---_1RF0LA_1RC0RE_1RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD1LC_1LE---_1RA0LF_1LG1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD1RC_1RE---_1LA0RF_1RG1RF_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD0LC_1LB0RE_1RG1RF_1RB1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD0RC_1RB0LE_1LG1LF_1LB1RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5822_15 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_0RB1LE_1RF0LB_0RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_0LB1RE_1LF0RB_0LG0RE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_16 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LA1LD_0RA1LF_1LB1RA_---0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RA1RD_0LA1RF_1RB1LA_---0RG_0RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_17 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RC0LD_0LE1LF_0RE1RA_1RE1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LC0RD_0RE1RF_0LE1LA_1LE1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_18 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF0LC_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_0LF0RC_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_19 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RG0LD_1LE1LF_0RB---_1RB0LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LG0RD_1RE1RF_0LB---_1LB0RC_0LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_20 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_1LE1LF_1RA1RC_0RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_1RE1RF_1LA1LC_0LG0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_---0LD_1LE1RF_1RA0LG_1LC0RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_---0RD_1RE1LF_1LA0RG_1RC0LB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RD0LC_1RA1RB_1LF0RA_---1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LD0RC_1LA1LB_1RF0LA_---1RG_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_23 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD1RB_1LF1LC_0RB1RA_0LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_0RD1LB_1RF1RC_0LB1LA_0RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5822_24 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0LC_1RA1LC_0LF0RE_1RA0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0RC_1LA1RC_0RF0LE_1LA0LA_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
