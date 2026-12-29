(* CTL7D_6246.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6246) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_00 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RE0LD_1RF1RF_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LE0RD_1LF1LF_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_01 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RD0RC_1LE1LF_1LG1LA_---1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LD0LC_1RE1RF_1RG1RA_---1RE_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_02 : ~halts (TM_from_str "1RB1RC_1LA1LD_1LF0RB_0RA1LE_---1LC_0RG0LC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_1RF0LB_0LA1RE_---1RC_0LG0RC_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LF1LD_1RA1RE_1LF0RB_1LG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0RF1RD_1LA1LE_1RF0LB_1RG1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6246_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD1LF_0RC0LE_0LF0LD_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD1RF_0LC0RE_0RF0RD_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_05 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA1LC_0RG1RE_1RA0LF_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA1RC_0LG1LE_1LA0RF_0LA1RF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_06 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RC_0RE0LF_1RF1RA_1LF1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LC_0LE0RF_1LF1LA_1RF1RG_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_07 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LC1RA_1LD0RE_---0RF_0RG1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0RC1LA_1RD0LE_---0LF_0LG1RA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LC1RA_1LD1LB_0RF0RE_0RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RC1LA_1RD1RB_0LF0LE_0LG0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6246_09 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1RB_1LE0RE_1RD0LF_1LG0LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD1LB_1RE0LE_1LD0RF_1RG0RA_1LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_10 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_---1RE_0RF0LF_0RG0LD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_---1LE_0LF0RF_0LG0RD_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6246_11 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LD_1RA0LD_1LF0RF_1RE0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RD_1LA0RD_1RF0LF_1LE0RG_0RD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_0LF1LG_0LC0RA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_0RF1RG_0RC0LA_0RC0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_13 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1LD1LA_0RB0RE_1LD0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1RD1RA_0LB0LE_1RD0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_14 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_1RF1RA_---1LE_1RC0LE_1RB1LG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_1LE0LF_1RB1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_1RE0RF_1LB1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_16 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF0LA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_17 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RG_0LD1RA_0RB1LF_0LA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LG_0RD1LA_0LB1RF_0RA0RB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_18 : ~halts (TM_from_str "1RB1RG_0RC1LF_0RD1RC_1LE0RG_1LB1LA_---0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_0LD1LC_1RE0LG_1RB1RA_---0RG_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6246_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_0RE1RA_---1RF_1LB0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_0LE1LA_---1LF_1RB0RF_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6246_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE1RE_0LC0RC_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE1LE_0RC0LC_0LB1LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
