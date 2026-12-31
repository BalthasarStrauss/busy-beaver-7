(* SBC7_18044.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18044) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18044_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LB_1RE0RB_1RG1RF_1RE0RE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18044_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RC1RD_0RE0LG_1RF0RA_1RA1LB_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18044_02 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RG_1LD0LE_0LF1LE_1RA1RC_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18044_03 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RE1RA_1RF0RF_0RA1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18044_04 : ~halts (TM_from_str "1RB---_0LC0LC_1LE1RD_0RB0RE_1RF1LB_1RA0RG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18044_05 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_1LC1RD_0RA1RF_1RG0LE_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18044_06 : ~halts (TM_from_str "1RB---_0LC0RC_0LF1LD_0RD0LE_1LC1RF_0RG0RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18044_07 : ~halts (TM_from_str "1RB---_0LC0RC_0RE0LD_1RE1LD_1RF1RG_1LE0RA_0LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18044_08 : ~halts (TM_from_str "1RB---_0LC0RC_1RF1RD_1LE0LB_0RD1LE_1RF1RG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18044_09 : ~halts (TM_from_str "1RB---_0LC0RE_0LE0RD_1LB1RF_1RF0RD_1RF1RG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18044_10 : ~halts (TM_from_str "1RB---_0LC0RE_0RC0LD_1LE1RF_0LF1LC_0RG0RA_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18044_11 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0RB_1RB0LF_1RD0RG_0LG1LC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18044_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RF1LD_1RB0LF_1RD0RG_0LG1LC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18044_13 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0RA_1RE0LF_0RD0LG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18044_14 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_0RA1RA_0LE1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
