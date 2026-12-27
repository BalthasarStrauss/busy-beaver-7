(* CTL7D_2905.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2905) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1RB0LB_1RF0RB_0RD0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1LB0RB_1LF0LB_0LD0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_01 : ~halts (TM_from_str "1RB1LD_0LC---_0RA0LD_1RE0LG_1RF0RC_1LA0LE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LA0RD_1LE0RG_1LF0LC_1RA0RE_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_02 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0LD_1RE0LC_0RF0RC_1LC0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RG0RD_1LE0RC_0LF0LC_1RC0LA_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_03 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0LD_1RE0LC_0RF0RC_1LC0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RG0RD_1LE0RC_0LF0LC_1RC0LA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_04 : ~halts (TM_from_str "1RB1LD_0LC0RA_---1LD_0LE0RE_1RF0LF_1RG1LB_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LA_---1RD_0RE0LE_1LF0RF_1LG1RB_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_05 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE0LE_0LG0RF_0LB1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE0RE_0RG0LF_0RB1LC_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LG_0LA0LD_1RG0RE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RG_0RA0RD_1LG0LE_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_07 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1LE1LE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1RE1RE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2905_08 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_1LB0LE_1RG0RF_1RC1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1RD1LE_1RB0RE_1LG0LF_1LC1LA_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2905_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LE_0LE1RG_1RF0RA_1LG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RE_0RE1LG_1LF0LA_1RG1LE_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_10 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD0RC_0LE0LE_0LC0LF_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD0LC_0RE0RE_0RC0RF_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC0LA_1LA0LA_0RF0RA_---0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC0RA_1RA0RA_0LF0LA_---0LG_0LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0LE_1LA0RF_1LF1RB_---1RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0RE_1RA0LF_1RF1LB_---1LG_0LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD1LE_1LE0RA_1LA0LA_---0RG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD1RE_1RE0LA_1RA0RA_---0LG_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_15 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RA0RA_0LE1LG_1RD1LF_1LA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LA0LA_0RE1RG_1LD1RF_1RA1RD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_16 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LC0LA_---0RF_1LG0RC_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RC0RA_---0LF_1RG0LC_1RG1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_17 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RA1LB_---0LE_1RA0LB_0LE0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LA1RB_---0RE_1LA0RB_0RE0LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1RD_1LA0LA_0RF1RE_0LA1RG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1LD_1RA0RA_0LF1LE_0RA1LG_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_19 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RE0RD_1LA0LE_0RF1LA_0LD---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LE0LD_1RA0RE_0LF1RA_0RD---_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_20 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_0LG1LE_1RF0LA_1LC1RF_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_0RG1RE_1LF0RA_1RC1LF_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_21 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RD_0RE0LE_1LC0LG_---1RB_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LD_0LE0RE_1RC0RG_---1LB_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_22 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RG_1RE1LD_0RC1RE_0LD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LG_1LE1RD_0LC1LE_0RD1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RF_---0LE_1RB0LB_1LG0RC_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA1LF_---0RE_1LB0RB_1RG0LC_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2905_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RG_1LE0LB_1RF0LD_0LB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LG_1RE0RB_1LF0RD_0RB0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
