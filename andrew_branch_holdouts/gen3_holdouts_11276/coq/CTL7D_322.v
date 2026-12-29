(* CTL7D_322.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_322_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_322_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_322_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.
