(* SBC7_18169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18169_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LC_0RF0LE_0LF0RA_1RG1RD_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18169_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG0LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18169_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18169_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1LC_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18169_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG0LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18169_05 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18169_06 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG0LB_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18169_07 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG0LC_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18169_08 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RB0LE_1LA1LB_1RG1RD_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18169_09 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RB0LE_1LA1LB_1RG1RD_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18169_10 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE1LB_1LB1RG_0RE0LA_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18169_11 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE1LB_1LB1RG_0RE0LE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18169_12 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE1LB_1LB1RG_0RE1RA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18169_13 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RE1LA_1RF0LC_1LD0RA_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18169_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LD_1RF0LD_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
