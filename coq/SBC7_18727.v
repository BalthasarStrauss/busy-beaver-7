(* SBC7_18727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18727_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LE_1LE1RG_0LA0RE_0LC1LE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18727_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LE_1LE1RG_0LA0RE_0LC1LE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18727_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LE_1LE1RG_0LA0RE_0LC1LE_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18727_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1LE0RF_0LA0LD_0RE1LG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18727_04 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LG_1LE1LB_0LF1LE_1RB0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RG_1RE1RB_0RF1RE_1LB0RD_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18727_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RB_1LE0RF_0LF0LA_1RB0LG_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18727_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RB_1LE0RF_0LF0LA_1RB0LG_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18727_07 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LE_0RE0LA_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18727_08 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1LG_1LE1RA_0LB---_0RD0LF_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18727_09 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RG_1LE0RA_0LA0LB_1LE0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18727_10 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RG_1LE0RA_0LA0LB_1LE0RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_18727_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RG_1LE0RA_0LA0LB_1LE0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18727_12 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD1RG_1LE---_0LA0RG_0LE0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18727_13 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0LE_1LE0RF_0LB1LB_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18727_14 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0LE_1LE0RF_0LB1LE_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.
