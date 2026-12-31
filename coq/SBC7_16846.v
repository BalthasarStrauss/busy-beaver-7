(* SBC7_16846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16846_00 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RF_1LE1RE_---1LC_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16846_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_0LD0RA_1RE---_1LF0LG_1RC0LE_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_02 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0LG0LF_0LE0RC_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16846_03 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0RA1LF_1RF0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_04 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1RF0LF_1LG0RC_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16846_05 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1RF0LF_1RG0LB_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_06 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1RF0LF_1RG0LB_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_07 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1RF0LF_1RG0LB_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_08 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1RF0LF_1RG0LB_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_09 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1RG0LF_1LD0LB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16846_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE0LG_1LB1LF_1RF1LA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16846_11 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE0LG_1RF0LF_1LD0RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_12 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE0RG_0LF0LD_1RF1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16846_13 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE0RG_0LF0LD_1RF1RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16846_14 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE1RE_1RG0LF_1RC0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
