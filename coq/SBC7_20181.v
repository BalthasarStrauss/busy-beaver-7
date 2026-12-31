(* SBC7_20181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20181_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1RF_1LC0LE_1LF1LA_1RE1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1LF_1RC0RE_1RF1RA_1LE1RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20181_01 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0LE_0RC0LB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20181_02 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0RF_1LE0LG_1LF0LD_0RA0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_20181_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0RG_1LE0LF_1RE0LD_1LB1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [0] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_20181_04 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1LD_1LE0LF_0RB1LD_1LG1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RB1RD_1RE0RF_0LB1RD_1RG1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_20181_05 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RF_1LE0LG_0LA0LD_1RA---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_20181_06 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RF_1LE0LG_0LF0LD_1RA---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_20181_07 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RF_1LE0LG_1LF0LD_1RA---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20181_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RG_1LE0LF_0RD0LD_0LC0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20181_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RG_1LE0LF_0RD0LD_0LC1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_20181_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RG_1LE0RG_0LA0LF_1LE0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_20181_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB1RG_1LE0RG_0LG0LF_1LE0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20181_12 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0RF_1LE---_0RA0LF_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20181_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0RF_1LE---_1RB0LF_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20181_14 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA1RG_1LE1RF_0LG0LD_0RE---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
