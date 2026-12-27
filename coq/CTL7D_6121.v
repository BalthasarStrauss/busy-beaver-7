(* CTL7D_6121.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6121) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6121_00 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RF0RD_1LE1RD_1LB1RG_0RE0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_0LF0LD_1RE1LD_1RB1LG_0LE0LD_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_01 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_1LE1RD_0RF0LG_0RA0LE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RD1RC_1RE1LD_0LF0RG_0LA0RE_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_02 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_0RD1RE_0RA1RE_1RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_0LD1LE_0LA1LE_1LG0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_03 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LB_1RB1LD_1LG0RF_1RA0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RB_1LB1RD_1RG0LF_1LA0RD_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RD1LC_---1RE_0RC1RF_1RA1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LD1RC_---1LE_0LC1LF_1LA1RB_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_05 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RE0LD_1LB1LC_0LC0RA_1RG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LE0RD_1RB1RC_0RC0LA_1LG---_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_0RA0RE_0LD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_0LA0LE_0RD0LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6121_07 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RE1LD_1RB0LD_0RC1RA_---1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LE1RD_1LB0RD_0LC1LA_---1RG_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_0RA1LD_1LG1RA_1RE0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RC_0LA1RD_1RG1LA_1LE0LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LF1LD_1RE---_0RC0RB_0LC0LG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RF1RD_1LE---_0LC0LB_0RC0RG_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD1LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_0RE1LD_0RB1LA_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_0LE1RD_0LB1RA_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_12 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LE0LD_1RE---_0LA1LG_0RB0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RE0RD_1LE---_0RA1RG_0LB0RC_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6121_13 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RG_1LE0RC_1RG0LF_1LC1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LG_1RE0LC_1LG0RF_1RC1RE_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_14 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD1RA_0LE0LF_---1LB_1LG0RC_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1LD1LA_0RE0RF_---1RB_1RG0LC_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_15 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LC0RB_1LE1RA_0RC0LF_0LD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RC0LB_1RE1LA_0LC0RF_0RD1LG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_16 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RB1LD_1LE0LE_0RF0RC_---1RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LB1RD_1RE0RE_0LF0LC_---1LA_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_0LE0LC_1LF1LD_1LA0RF_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_0RE0RC_1RF1RD_1RA0LF_0RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_18 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_1RF1RA_0LF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_1LF1LA_0RF0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_19 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LA0LD_1LB---_0LB0RF_0RA1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RA0RD_1RB---_0RB0LF_0LA1LF_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_20 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RA0LD_1RE1LE_1RB0LF_0RC0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LA0RD_1LE1RE_1LB0RF_0LC0RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_21 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0RG_1LE0RB_0LF0LE_1LB0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1LD0LG_1RE0LB_0RF0RE_1RB0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_22 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RF_1RB1LE_0RG1LB_---0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LF_1LB1RE_0LG1RB_---0RE_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_23 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RE_0RE0LD_1RA0LF_1RE1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LE_0LE0RD_1LA0RF_1LE1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6121_24 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RE_0RC0LB_1RF0LA_---0RA_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB0LE_0LC0RB_1LF0RA_---0LA_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
