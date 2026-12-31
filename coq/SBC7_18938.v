(* SBC7_18938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_00 : ~halts (TM_from_str "1RB0RD_0LC---_1LF0LD_0RE0RB_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_01 : ~halts (TM_from_str "1RB0RD_0LC---_1LF0RD_0RE0RB_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_02 : ~halts (TM_from_str "1RB0RD_0LC---_1LF1RD_0RE0RB_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18938_03 : ~halts (TM_from_str "1RB0RD_0LC---_1LF1RD_1RE0LG_0RC0RF_0LD1RA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18938_04 : ~halts (TM_from_str "1RB0RD_0LC---_1LF1RD_1RE0LG_0RC1RG_0LD1RA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_05 : ~halts (TM_from_str "1RB0RD_0LC---_1LG1LD_0RE0RB_1LG1RF_1RD0LD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18938_06 : ~halts (TM_from_str "1RB0RD_0LC---_1RC0LD_1LE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18938_07 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LC_1LE0RF_1RF1LC_0LD1RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_08 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE0RF_1LB1RC_0LG0RA_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_09 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18938_10 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LF_1LB1RC_0LG0RA_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_11 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LF_1LB1RC_0LG0RA_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18938_12 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE0RG_1LB1RC_0RE1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18938_13 : ~halts (TM_from_str "1RB0RD_0LC---_1RG0LD_1LE0LG_1RF1RA_1LB1RC_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18938_14 : ~halts (TM_from_str "1RB0RD_0LC0LA_0LD1RC_1RF0RE_1LB---_1RF0RG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
