(* CTL7D_020.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 20) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_00 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA1RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_020_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD0RF_1RE1LD_---0LC_1LA0RB_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD0RF_1RE1LD_---0LC_1LA1RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RF_1RE1LD_---0LC_0RA0RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RF_1RE1LD_---0LC_0RA0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RF_1RE1LD_---0LC_0RA1RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_020_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RF_1RE1LD_---0LC_0RA1RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
