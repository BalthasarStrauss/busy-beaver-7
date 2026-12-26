(* CTL7D_2152.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0RA_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0LA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0RA_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0LA_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0RA_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0LA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0RA_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---0RA_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---0LA_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---1LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---1RA_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---1LA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---1RA_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---1LA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---1RA_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1LE1LD_1LB1LA_---1LA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1RE1RD_1RB1RA_---1RA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2152_16 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LB_0RC0LF_0RA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RB_0LC0RF_0LA1RB_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2152_17 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LB_0RC1RB_0RA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RB_0LC1LB_0LA1RB_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_18 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_19 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_1RA1LE_1RF0LE_1LD1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD---_1LA1RE_1LF0RE_1RD1RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_20 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_1RC1LE_1LF0LB_0LG1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD---_1LC1RE_1RF0RB_0RG1RC_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_21 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RB_1RA0LE_1RF1LB_0RD---_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LB_1LA0RE_1LF1RB_0LD---_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_22 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RB_1RA0LE_1RF1LB_0RD---_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LB_1LA0RE_1LF1RB_0LD---_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_23 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RB_1RA0LE_1RF1LB_0RD0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LB_1LA0RE_1LF1RB_0LD0LB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2152_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RB_1RA0LE_1RF1LB_0RD1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LB_1LA0RE_1LF1RB_0LD1LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
