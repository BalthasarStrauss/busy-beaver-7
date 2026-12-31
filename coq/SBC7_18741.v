(* SBC7_18741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18741_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RG_1LE---_0LA0RG_0LE0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18741_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RC_0LE0RB_0LA1RF_0RC0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18741_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RB_1LC1RA_1LA---_1LA0LG_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18741_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD1RD_0RG1RE_1LA---_0LG1LA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18741_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LA_1LE0RE_0LB1RC_0LG---_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0RA_1RE0LE_0RB1LC_0RG---_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18741_05 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LA_1LE0RE_0LB1RC_0LG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0RA_1RE0LE_0RB1LC_0RG---_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18741_06 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD0LA_1LE0RE_0LB1RC_0LG---_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD0RA_1RE0LE_0RB1LC_0RG---_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18741_07 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD---_0LE0RF_1LA1RE_0RG0LE_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18741_08 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18741_09 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_18741_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0LA_0RA1LE_---1LB_1LA1RB_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [1] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18741_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD0LD_1LE1RD_1RF0RA_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18741_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1LE_1RE1LC_1RA1LF_---0RG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1RE_1LE1RC_1LA1RF_---0LG_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [1] [0] [1] [0] [0;1;1;0] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18741_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RA_0LA0RE_0RG0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18741_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RG_0LE---_1LA0RB_1LA1RF_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
