(* CTL7D_4063.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4063) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LC_1LE0RE_1LA1LE_1RA0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RC_1RE0LE_1RA1RE_1LA0LD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LF_1LE1RA_1LF1RA_1RE0LC_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RF_1RE1LA_1RF1LA_1LE0RC_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1LE0LE_0LF0LD_0RG0RB_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_1RE0RE_0RF0RD_0LG0LB_0LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4063_03 : ~halts (TM_from_str "1RB1RG_1RC0LB_1RD0LF_1RE0RD_1LC0RA_1RA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1LD0RF_1LE0LD_1RC0LA_1LA1RB_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1LE1LG_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1RE1RG_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_05 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_08 : ~halts (TM_from_str "1RB1RG_1RC1LC_0RD0RF_1LE0LD_1LB0RD_1RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_0LD0LF_1RE0RD_1RB0LD_1LA0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_09 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD1LC_1RG1LE_0LC1LF_0LB---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1RD1RC_1LG1RE_0RC1RF_0RB---_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_10 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RF_1RA1LE_0LF0LD_1RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LC_1RD0LF_1LA1RE_0RF0RD_1LD0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4063_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
