(* CTL7D_4494.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4494) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_0RD0LE_1RF---_0RF0RB_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_0LD0RE_1LF---_0LF0LB_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_01 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LF0LD_1RE0LC_0RE1RF_1LG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RF0RD_1LE0RC_0LE1LF_1RG1LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_02 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1RE---_0RF1LG_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1LE---_0LF1RG_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_03 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF1LD_0RE---_1LB0LC_0RF1RE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF1RD_0LE---_1RB0RC_0LF1LE_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_04 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0LF_0LA0LE_1LA0LC_---1RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0RF_0RA0RE_1RA0RC_---1LG_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_1LD0LE_1RF1LE_1RG0LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_1RD0RE_1LF1RE_1LG0RD_0LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RD0LD_1LA1LD_0RF1RG_---1RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LD0RD_1RA1RD_0LF1LG_---1LB_0RG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LG0LD_1LA1LD_0RF1RF_1LC1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RG0RD_1RA1RD_0LF1LF_1RC1LB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_08 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD---_0LE0RA_0LF1LE_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD---_0RE0LA_0RF1RE_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LD0LA_1RE0LB_1RF0RF_0RG---_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RD0RA_1LE0RB_1LF0LF_0LG---_0LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_10 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD0LA_1RE---_0RE1RF_1LG0LA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_0RD0RA_1LE---_0LE1LF_1RG0RA_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4494_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LC_1RE0LB_0RF---_0RG1RA_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD1RC_1LE0RB_0LF---_0LG1LA_0RB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RG1LD_0LE0LD_1LF---_0RF0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LG1RD_0RE0RD_1RF---_0LF0LA_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_1RE0LF_0RF1RC_1LG1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_1LE0RF_0LF1LC_1RG1RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LC1LD_0LE0LD_0RF---_1LA0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RC1RD_0RE0RD_0LF---_1RA0LG_1RE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_15 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD---_1LG0RE_0LA0RF_1LD1LA_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD---_1RG0LE_0RA0LF_1RD1RA_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_16 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LC1LD_0LG1RE_0RE0RF_1RG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0RC1RD_0RG1LE_0LE0LF_1LG---_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_17 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD1LA_1LC---_0RE0RF_1LG1RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1LD1RA_1RC---_0LE0LF_1RG1LC_0RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_18 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD0RF_---1LE_0LF1LE_0RA1LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD0LF_---1RE_0RF1RE_0LA1RG_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LC1LD_1LE0LF_0RA0LG_1RD0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RC1RD_1RE0RF_0LA0RG_1LD0LB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_20 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC1RD_1RA1LA_0LF1LG_1RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RC1LD_1LA1RA_0RF1RG_1LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_21 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD1RG_1LE---_1RF1LD_1LA0RC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0RD1LG_1RE---_1LF1RD_1RA0LC_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_22 : ~halts (TM_from_str "1RB0LE_0RC1LE_0RD1RG_1LE1RF_0LB0LA_1RC1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_0LD1LG_1RE1LF_0RB0RA_1LC1LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_23 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD1RF_1LB0LA_0LD1LB_0RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1RD1LF_1RB0RA_0RD1RB_0LG0RB_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4494_24 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD0LC_0RE---_1LA0RG_0LF1LC_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0RD0RC_0LE---_1RA0LG_0RF1RC_1RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
