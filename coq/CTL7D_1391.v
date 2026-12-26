(* CTL7D_1391.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1391) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_00 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0LC_0LE1LF_1RA1LC_0LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0RC_0RE1RF_1LA1RC_0RG0LC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1391_01 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RD1LA_0LG1RE_0RF1RE_1LB0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LD1RA_0RG1LE_0LF1LE_1RB0RC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1391_02 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RB0LD_1LC0LF_0RA1RF_1RE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LB0RD_1RC0RF_0LA1LF_1LE1LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE1LD_1LC0LE_0RD0RA_1LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE1RD_1RC0RE_0LD0LA_1RA1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_1LE---_1RA0RF_0RB1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_1RE---_1LA0LF_0LB1LG_1RG0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LB_1RE0LC_0RA0RD_0LE---_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RB_1LE0RC_0LA0LD_0RE---_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_06 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RE0LD_1RC0LA_1RF1RC_1LA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_0LE0RD_1LC0RA_1LF1LC_1RA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_07 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RG1RD_1LD0RE_1LF1RC_1LA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LG1LD_1RD0LE_1RF1LC_1RA0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RG1RD_1LD0RE_1LF1RC_1LA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LG1LD_1RD0LE_1RF1LC_1RA0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LD_1RE0LC_0RB0RA_1RG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RD_1LE0RC_0LB0LA_1LG0LC_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LD_1RE0RF_1LA1RA_0LG1LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RD_1LE0LF_1RA1LA_0RG1RF_1LB0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_12 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RD_1RC1LE_1LC0LA_0RG0LC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LD_1LC1RE_1RC0RA_0LG0RC_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RF_1RE0RA_1LF---_1RG1LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LF_1LE0LA_1RF---_1LG1RA_1LB1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_14 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RG_1LE0LG_1LA1LD_---1LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD0LG_1RE0RG_1RA1RD_---1RD_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_15 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD---_1RE0LA_1RF0RA_1LG0LB_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD---_1LE0RA_1LF0LA_1RG0RB_0LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_16 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RA_1RE0LB_1LA1LE_---1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LA_1LE0RB_1RA1RE_---1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1LA_1RE0RG_1LB1RB_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1RA_1LE0LG_1RB1LB_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE1RC_1LF1RB_0LA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE1LC_1RF1LB_0RA1RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_19 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0LE_1RE1RG_1LF0RA_1RE0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0RE_1LE1LG_1RF0LA_1LE0RA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1RG_0RE---_1LE0LA_1RC1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1LG_0LE---_1RE0RA_1LC1RG_1LB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1RG_0LE0LC_1LE1LA_0RB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1LG_0RE0RC_1RE1RA_0LB0RA_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RB_1LA0LC_1LC1RB_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LB_1RA0RC_1RC1LB_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RE_1LE1RG_1LF1RB_0LA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LE_1RE1LG_1RF1LB_0RA1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1391_24 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RG_1RB1LE_1RE0LC_1RA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LG_1LB1RE_1LE0RC_1LA0LC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
