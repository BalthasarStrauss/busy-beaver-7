(* SBC7_18679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18679_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE1RG_0RA0RD_0RB1RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18679_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LF0RD_1RE---_1LA0RA_0LG0RB_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18679_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE0RD_1RC0RG_1LE0LA_1LA1RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18679_03 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE0RD_1RC0RG_1LE0LA_1LA1RF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18679_04 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE1LD_0LC0RA_0RF0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18679_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RA1LD_1LA1RD_1RG1RB_---1LG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18679_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RC0LD_1LA0RF_1RD---_1RG1LC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18679_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RC0LD_1LA0RF_1RD0RG_1RE1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18679_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_0RB0RE_1RD1LG_0RB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18679_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1RC_1RB0LC_1RF---_0RD0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18679_10 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LG0RD_1RE---_1LA0RF_0RC0LG_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18679_11 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0LD_1LA0RE_1RC1RB_---1LG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18679_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0RB_0LE0RC_1RG1RF_1LA1RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F F C [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18679_13 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE0RD_1LE0RG_1RA0RC_0LB1LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18679_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_1LF0LA_0LC1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_1RF0RA_0RC1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
