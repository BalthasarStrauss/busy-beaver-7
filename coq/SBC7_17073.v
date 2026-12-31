(* SBC7_17073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17073_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LB_1LC0RF_1RG1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17073_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LB_1LC0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17073_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LE_0LG0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17073_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LE_1LC0RF_1RG1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17073_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LE_1LC0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17073_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_0RG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17073_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17073_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LC_1RE1LB_---0RF_0LG0RA_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD0RC_1LE1RB_---0LF_0RG0LA_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17073_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RB0LB_1RF0LC_0LB0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RC_1LB0RB_1LF0RC_0RB0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17073_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RB0LB_1RG0LF_---1LC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RC_1LB0RB_1LG0RF_---1RC_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17073_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RB0LB_1RG0RF_0LD1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RC_1LB0RB_1LG0LF_0RD1LB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17073_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE1RD_1RA1RC_1LF0RF_0LG0LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17073_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LE1LD_0LB0LG_0RB---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF0RD_1RE1RD_0RB0RG_0LB---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17073_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0RD_0RG0LE_0RC0LE_1LA---_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17073_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF1LD_1LE---_0LB0RG_1RB0LD_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF1RD_1RE---_0RB0LG_1LB0RD_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
