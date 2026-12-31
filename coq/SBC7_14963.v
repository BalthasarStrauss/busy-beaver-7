(* SBC7_14963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14963_00 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RD1LB_1LE---_1RF1LD_0RG0RA_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14963_01 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LG1LD_1RE1LA_1RA1RD_0RD0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14963_02 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LG1LD_1RE1LA_1RA1RD_0RD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_03 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_---0RE_1LF1LB_1RG0RG_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_04 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_---1RE_1RA1LB_1RG0RG_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_05 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_0LD1RE_1RA1LB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_06 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA0RE_0LC1LB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_07 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA0RE_0LC1LE_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_08 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA0RE_0LF1LB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_09 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA0RE_1LF1LB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14963_10 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA1RE_1RA1LB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14963_11 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RE0LD_1LC1RD_1RA0RB_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14963_12 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RE0LD_1LC1RD_1RA1RE_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14963_13 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RA1LD_1RE1RG_0RF0LB_1RG---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14963_14 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RD1RD_0RE0RC_1LF1RA_0LG---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
