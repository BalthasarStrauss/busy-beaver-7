(* SBC7_18819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_18819_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18819_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18819_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18819_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_18819_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RF0LF_0LG0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18819_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RF1LE_---0LB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RF1LF_1LG0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_1RE0LF_0LG1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18819_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_1RE0LF_1LG1LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_18819_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LD0LD_1RA0LE_0LF1RC_0RG1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.
