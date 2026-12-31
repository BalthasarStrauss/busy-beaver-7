(* SBC7_16589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16589_00 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LE_0LC1LA_1LC1RE_1RB0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16589_01 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LE_0LC1LA_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16589_02 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LE_1RE0RA_1LC1LB_1RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16589_03 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LG_1RE1LA_1LB1LC_0RA0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16589_04 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1LE_0LC---_1LF0RA_1LG0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16589_05 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1LF_1RE---_0LF1LA_1LG0LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16589_06 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1LF_1RE---_0LF1RA_1LG0LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16589_07 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1LF_1RE---_0LF1RA_1LG0LC_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16589_08 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD0LD_1LE---_0RC1LF_1LA0RC_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_16589_09 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD0LD_1LE---_0RC1LF_1LA0RC_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_16589_10 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD0LD_1LE---_1RE1LF_1LA0RC_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16589_11 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE0RA_1LF0LC_0RA1RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16589_12 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RF_0LE---_0LA1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16589_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RF_0LE---_0LC1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_16589_14 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LB_0LE---_1LG1LF_1RF0LE_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
