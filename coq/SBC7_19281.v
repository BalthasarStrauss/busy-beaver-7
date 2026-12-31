(* SBC7_19281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=011 *)
Lemma sbc7_19281_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD1RA_0LE0LD_0RE1LB_1LE0RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] [0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_19281_01 : ~halts (TM_from_str "1RB0RG_1RC1LG_0RD1RA_0LE1RC_1RF0RC_0LB---_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C A [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_19281_02 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LE_1LC0RB_0LD1LF_1LC0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_19281_03 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LE_1LC0RB_0LD1LF_1LF0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19281_04 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LF_1LE1RA_1LF0LF_0RD1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19281_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LF_1LE1RA_1LF1RF_0RD1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19281_06 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RA_1LE1RD_0RD0LF_1RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19281_07 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RG_1LA0LE_---1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19281_08 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RG_1LG0LE_---1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19281_09 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RG_1RE0LE_---1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_19281_10 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RA_1LF0LE_1RA0LC_0LB---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19281_11 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0LD_0RE1LF_1LF0LG_0LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19281_12 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0LD_0RE1LF_1LF1LG_0LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19281_13 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0RA_1LD0LE_0LF1LE_1RA1RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19281_14 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0RA_1LD0LE_0LF1LE_1RF1RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
