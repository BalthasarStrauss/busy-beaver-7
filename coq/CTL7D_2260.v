(* CTL7D_2260.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2260_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RB_1LE0LD_1LF0LA_0RE1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LB_1RE0RD_1RF0RA_0LE1LD_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_01 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0LA_1LE1RE_0RF1LC_---1RB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0RA_1RE1LE_0LF1RC_---1LB_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_02 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1LA_1RE1RA_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1RA_1LE1LA_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_03 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD1RA_1RE1LF_---0LB_1LA1LD_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD1LA_1LE1RF_---0RB_1RA1RD_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0RA_0RE0LC_1RF1RE_1RC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0LA_0LE0RC_1LF1LE_1LC---_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2260_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0RA_1RE0LD_1LE1RF_---1RC_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0LA_1LE0RD_1RE1LF_---1LC_1LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_06 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD0RA_0LE0LC_1RG0LF_0RD---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD0LA_0RE0RC_1LG0RF_0LD---_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_07 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD1LC_1LE0RC_---1LF_1LG0RB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD1RC_1RE0LC_---1RF_1RG0LB_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_08 : ~halts (TM_from_str "1RB1LG_1LC0LE_---1LD_0RB1LE_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_---1RD_0LB1RE_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_09 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0LD_1LE1LD_0RF0LA_0RA1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0RD_1RE1RD_0LF0RA_0LA1LF_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1RD_0LD0RB_0LF0LC_1LA1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1LD_0RD0LB_0RF0RC_1RA1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RB1RD_1RB1LE_0LF1LD_1RC0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LB1LD_1LB1RE_0RF1RD_1LC0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RD1LB_0RA1RD_1LB0LF_0LA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LD1RB_0LA1LD_1RB0RF_0RA0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_13 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RA1LD_0LE1LB_1RF0LA_0RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LA1RD_0RE1RB_1LF0RA_0LF0LC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_14 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA1LD_1RA0RF_1RE0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA1RD_1LA0LF_1LE0RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_15 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RD_0RE1LF_1LC0RB_0RG0LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LD_0LE1RF_1RC0LB_0LG0RA_0RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_16 : ~halts (TM_from_str "1RB1LG_1RC0LB_0RD0LF_0RE1RB_1RF1RB_1LC1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0LD0RF_0LE1LB_1LF1LB_1RC1RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_17 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD0LA_1LE0RC_0LB1RF_---1RE_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD0RA_1RE0LC_0RB1LF_---1LE_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_18 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RB_1LE1LE_1RF0LD_---0LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1RD0LB_1RE1RE_1LF0RD_---0RG_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_19 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LG_1RE1RB_0LB---_1RA0LB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RG_1LE1LB_0RB---_1LA0RB_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_20 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD0RE_---0LE_1RF0RF_1LA1LB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD0LE_---0RE_1LF0LF_1RA1RB_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_21 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LD0RD_1RF0LE_1RF1LE_---1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RD0LD_1LF0RE_1LF1RE_---1LA_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_22 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_---0LE_0LA0RA_1LE0LC_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LB_---0RE_0RA0LA_1RE0RC_1RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_23 : ~halts (TM_from_str "1RB1RA_0LB0RC_1RD0LC_0RE0RG_1LF1RE_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB0LC_1LD0RC_0LE0LG_1RF1LE_1RC0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2260_24 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RA1LD_0LE1LF_1LC1LE_0LG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_0LA1RD_0RE1RF_1RC1RE_0RG1RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
