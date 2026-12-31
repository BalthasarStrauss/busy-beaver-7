(* SBC7_8353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=25000 bsz=6 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_8353_00 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RG_0LE---_1LA0LF_0RC1RD_1RB1RF") c0.
Proof. solve_sbc7_vm 25000%N 6%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8353_01 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB1LA_0LE1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB1RA_0RE1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8353_02 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0RF_1LE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_8353_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0LE0RB_0LF1RF_1RD---_0LA1RD") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat D D G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_8353_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LF1LD_0RE0LE_0RA0LB_1RE0RF_1RB---") c0.
Proof. solve_sbc7_vm 25000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8353_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LA1LD_0LE---_0LB0LG_0LG0RE_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RA1RD_0RE---_0RB0RG_0RG0LE_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8353_06 : ~halts (TM_from_str "1RB0RG_1LC1LG_0LD1LC_1RD1RE_1RF0RA_---0LC_0LB1RE") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8353_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_0LC0LB_0LF1LE_1RF1RB_---1LC") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8353_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_1LC1LE_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8353_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0LG_1RE1LE_0RG0LF_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8353_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_0LC0RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_0RC0LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8353_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE1LG_0RF0LD_0LB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE1RG_0LF0RD_0RB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8353_12 : ~halts (TM_from_str "1RB1LB_0LC0RD_0LA1RD_0RE1LF_0RF0LC_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 25000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=11 qR=00 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_8353_13 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_1RF1LB_0LF0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_1LF1RB_0RF0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1;1] [0;0] [0;1] [0;0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=00 qR=11 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8353_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LB0LD_1LE1LB_1RF0LC_1RG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0;0] [1;1] [1;0;0] [1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;1;0;1;1] 15000%N. Qed.
