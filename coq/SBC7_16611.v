(* SBC7_16611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16611_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LC0LD_1RA0LE_1LD1RE_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16611_01 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_0LE1LF_0LA0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16611_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_0LG1LF_0LA1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16611_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_1LC1LF_0LA1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16611_04 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_1LE0LD_0LF1LF_1RB0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LA_1RE0RD_0RF1RF_1LB0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16611_05 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RF_1RE0LD_1LC0RA_1RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16611_06 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RD_0RE1LE_1RA0LF_1LB1RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_16611_07 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LA_1LE1LC_1LC0LF_---1LB_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_16611_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LE_0LC---_1LG1LF_1RC0LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_16611_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LE_0LC0RF_1LB1LC_1RB---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16611_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LF_1LE0RB_0RC1LE_0LA0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16611_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LF_1LE0RB_0RC1LE_0LA0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16611_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LG_1LE0RB_0RC0LF_0LA1RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16611_13 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0RG_1LE0RB_1RE0LF_1LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_16611_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1RC_1LE0RB_1RE0LF_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
