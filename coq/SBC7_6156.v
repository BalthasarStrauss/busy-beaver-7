(* SBC7_6156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_00 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_01 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_02 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_04 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RG_0RA0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_1LB0RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_1LB0RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_09 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_1LE1RA_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_10 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF0LB_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_11 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF0LB_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_13 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6156_14 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.
