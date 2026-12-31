(* SBC7_18172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_00 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1RD_1RE0RG_1LE0LF_0LC1LF_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_01 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LB0RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_02 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LB0RG_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_03 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_04 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RG_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_05 : ~halts (TM_from_str "1RB---_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18172_06 : ~halts (TM_from_str "1RB---_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RC0RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18172_07 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1LC_0RB1LA_0RG0LC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18172_08 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1LC_0RB1LA_0RG0LD_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_09 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LD_1RA1RB_0RE0RG_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18172_10 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LD_1RA1RB_0RE0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18172_11 : ~halts (TM_from_str "1RB---_0LC1RF_0RC0LD_1LE0RF_1LA0LF_1RG1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_18172_12 : ~halts (TM_from_str "1RB---_0LC1RF_1LF1LD_0LE0RB_1LB1LB_1RD0RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18172_13 : ~halts (TM_from_str "1RB---_0LC1RF_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18172_14 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LC1RD_1RF0RB_0RG0RE_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
