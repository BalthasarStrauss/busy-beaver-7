(* CTL7D_4539.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4539) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4539_00 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LB_1RE1LG_0RA0RE_0RE0LD_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RB_1LE1RG_0LA0LE_0LE0RD_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4539_01 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LB1LG_0RA0LB_1RC0RF_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_1RB1RG_0LA0RB_1LC0LF_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4539_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA1LD_1LE0LE_0RB0LD_0RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA1RD_1RE0RE_0LB0RD_0LG1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4539_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1RA0RE_1LA0LG_1LG---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1LA0LE_1RA0RG_1RG---_0RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4539_04 : ~halts (TM_from_str "1RB1RG_0RC0LG_0RD1LG_0LE0LA_1LF---_0LB1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RG_0LD1RG_0RE0RA_1RF---_0RB1RE_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4539_05 : ~halts (TM_from_str "1RB1RG_1LC---_0RA0LD_1RE1LE_1LD0LF_1LF1LB_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LA0RD_1LE1RE_1RD0RF_1RF1RB_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4539_06 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1LC_1LE1LF_0RF---_1RA1RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RD1RC_1RE1RF_0LF---_1LA1LG_0LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
