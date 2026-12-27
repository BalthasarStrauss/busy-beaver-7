(* CTL7D_2866.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2866) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE1LD_0RB0LF_1LC0LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE1RD_0LB0RF_1RC0RG_0RD1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LA1RB_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RA1LB_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LA1RE_0RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RA1LE_0LD0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RA0LD_1LE0LG_0LF---_0LG1LD_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1LA0RD_1RE0RG_0RF---_0RG1RD_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1LD_1RA0LC_0RG0RF_0RC0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1RD_1LA0RC_0LG0LF_0LC0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB1LD_1RE0LG_---0RF_1RB0LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LB1RD_1LE0RG_---0LF_1LB0RA_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_06 : ~halts (TM_from_str "1RB1LA_1RC0LF_0LD0RE_0LA1LD_1RF0RD_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0RD0LE_0RA1RD_1LF0LD_0LG0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2866_07 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---1LE_1RF0LE_0LD1RG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---1RE_1LF0RE_0RD1LG_0RB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_08 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_1RB0LE_1LC0LF_1LA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_1LB0RE_1RC0RF_1RA0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB---_1LE0RA_1LF0LF_1LG0LE_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB---_1RE0LA_1RF0RF_1RG0RE_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LD_1RE0LC_1RF0RG_1LC---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0RD_1LE0RC_1LF0LG_1RC---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LB_0LA1RG_1RF1LD_---0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RB_0RA1LG_1LF1RD_---0LG_1LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RC_0LE0LG_1LE0LA_0RC0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LC_0RE0RG_1RE0RA_0LC0LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1LF1LE_1RB0LD_0RG0RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1RF1RE_1LB0RD_0LG0LE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LD_---1LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RD_---1RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2866_15 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---0LG_1LB1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_16 : ~halts (TM_from_str "1RB1LB_0LC1LD_---1LA_1LC1LE_1RF0LE_1LC0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_---1RA_1RC1RE_1LF0RE_1RC0LG_1LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_17 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RF0LD_0LE0LB_1RG1LC_0RE1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1LF0RD_0RE0RB_1LG1RC_0LE1LB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_18 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LF_1RE1LD_1LA0RD_---1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RF_1LE1RD_1RA0LD_---1RG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2866_19 : ~halts (TM_from_str "1RB1LB_1LC---_0LF0RD_0LA1RE_1LD0RE_0LG1LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RF0LD_0RA1LE_1RD0LE_0RG1RD_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_20 : ~halts (TM_from_str "1RB1LB_1LC0LD_---0LD_1LE0LG_1RF1LE_1LA0RE_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---0RD_1RE0RG_1LF1RE_1RA0LE_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_21 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RF1LD_1LA0LG_1LB1RF_1RD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LF1RD_1RA0RG_1RB1LF_1LD0LG_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE0LD_0RB0LF_0LF1RC_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RE0RD_0LB0RF_0RF1LC_1RA1RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_23 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LC1LD_1LA0RF_0RC1RA_---0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RC1RD_1RA0LF_0LC1LA_---0LG_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2866_24 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA1LD_0LC0LG_0RF0RD_0RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA1RD_0RC0RG_0LF0LD_0LA0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
