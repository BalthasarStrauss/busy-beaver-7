(* SBC7_18104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18104_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RG_1LD0LE_0LF1LE_1RA1RB_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18104_01 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LC_1RD1RE_1RF0RG_0RA0LC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18104_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LD1LC_1RD1RE_1RF0RG_0RA0LC_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18104_03 : ~halts (TM_from_str "1RB---_0LC0LE_1LE0LD_0RE1LC_1RF1RG_1RA0RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18104_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RF1LD_0RE1RG_1LB1RC_0RE0RD_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18104_05 : ~halts (TM_from_str "1RB---_0LC0RA_1LD1RD_1RE0LF_0RF0RG_1LE0LC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18104_06 : ~halts (TM_from_str "1RB---_0LC0RC_0LE0LD_1LC1RD_0RF0RA_1RG0RC_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18104_07 : ~halts (TM_from_str "1RB---_0LC0RC_0LE0LD_1LC1RG_0RF0RA_1RG0RC_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18104_08 : ~halts (TM_from_str "1RB---_0LC0RC_0RE0LD_1RE1LD_1RF0RG_1LC0RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18104_09 : ~halts (TM_from_str "1RB---_0LC0RC_0RE0LD_1RE1LD_1RF1RG_1LC0RA_0LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=000110 d1a=- *)
Lemma sbc7_18104_10 : ~halts (TM_from_str "1RB---_0LC0RD_0LF0RD_0RE0LG_1RF1RE_1RG0RA_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;0;1;1;0] [0;0;0;1;1;0] [1;0;1;0;1;0] (@nil Sym) [1;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18104_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18104_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18104_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RE0LD_0RC1RF_0LF0RA_1LG1RA_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_18104_14 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1LD_0LB0RG_1RC1RF_0RA0RE_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.
