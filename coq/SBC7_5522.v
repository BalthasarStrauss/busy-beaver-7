(* SBC7_5522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_00 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LD0LB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_01 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LD0LB_0RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_02 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LD0LB_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_03 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LD0LG_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_04 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0RB0LG_0RE---_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_05 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RB0LB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_06 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RB0LB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_07 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RB0LB_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_08 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RB0LB_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_09 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RB0LG_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5522_10 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RE0LB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5522_11 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_1RE0LB_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5522_12 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RE1LD_1LB1RE_0RD1LA_---0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1LE1RD_1RB1LE_0LD1RA_---0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5522_13 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RE1LD_1LB1RE_0RD1LA_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1LE1RD_1RB1LE_0LD1RA_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5522_14 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RE1LD_1LB1RE_0RD1LA_0LG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1LE1RD_1RB1LE_0LD1RA_0RG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
