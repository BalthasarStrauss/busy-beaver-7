(* SBC7_8352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8352_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE1RG_0RB0RG_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0;0] [0;0] [1;0] [0;0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=00 qR=11 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8352_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LF1LD_0RE0LB_---0RF_1RA0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_1RF1RD_0LE0RB_---0LF_1LA0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F F C [0;0] [1;1] [1;0;0] [1;1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_8352_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1LD_0RA0LB_1RA0LF_1LE1RB_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_---1RD_0LA0RB_1LA0RF_1RE1LB_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat B B D [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8352_03 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LD1RA_1RE0LD_1LE0LA_0LC0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8352_04 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE0LA_1LB1LA_0RG1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0;0] [1;1] [1;0] [1;1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=00 qR=11 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8352_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_0RE---_1LF1LE_0RG0LC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_0LE---_1RF1RE_0LG0RC_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat G E C [0;0] [1;1] [0;1] [1;1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8352_06 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LE0LD_1LC1RC_1RA1RB_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 20000%N. Qed.

(* SBC7B mir=False T0=80000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_8352_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_0LB1RA_0RD0LC_0RA---_1LC0RC") c0.
Proof. solve_sbc7b_vm 80000%N 4%nat B C A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8352_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB1LF_0RD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=11 qR=00 d0=100010 d1=111010 d1a=111 *)
Lemma sbc7_8352_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RA_1LE0RG_0LA1LF_1LB0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F B [1;1] [0;0] [0;1;1] [0;0] [1;0;0;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1;1;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=11 qR=10 d0=1001 d1=1111 d1a=111 *)

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8352_11 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_1RF---_0LF1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001111 d1=011011 d1a=011011 *)
Lemma sbc7_8352_12 : ~halts (TM_from_str "1RB0RG_0LC1RA_0RF0RD_1RE---_1LF1RC_1LG0LE_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8352_13 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD0RG_1LE0RB_1RA1LF_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_8352_14 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RA_0LE1LD_0LF0LD_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat D B G [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 20000%N. Qed.
