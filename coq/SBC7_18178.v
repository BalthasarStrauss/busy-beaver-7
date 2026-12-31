(* SBC7_18178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18178_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0LE0RF_0LF1LD_1RA0LB_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18178_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0LE0RF_0LF1LD_1RA1RD_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18178_02 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LG_1RE0RA_1LF0RC_0LB0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;0] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18178_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE1RG_1RB0LF_0RC0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_18178_04 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LC_1RE0LG_0LF1RA_1RG0LC_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D B [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_18178_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RG_1LE1RB_0LF0LD_1LB0LG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD0LC_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD0LC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD0LC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18178_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE0RB_1RB0LF_1LD1LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18178_13 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0LE1RA_1RB1RF_0LG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18178_14 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0LE1RA_1RB1RF_1LC0LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
