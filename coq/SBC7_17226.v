(* SBC7_17226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17226_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RF_1LG0RE_---0LC_1RA0RD_0RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D F [1] [0] [1] [0] [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=11001 d1=10001 d1a=1 *)
Lemma sbc7_17226_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RG_1RA0LE_0LB0LF_1LC1LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LG_1LA0RE_0RB0RF_1RC1RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1] [1] [1;1;0;0;1] [1;0;0;0;1] [1;1;1;0;0] [1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17226_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD---_0LF0RE_0RG0LC_1RG1RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=- *)
Lemma sbc7_17226_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD---_1LE0RA_0LB0RF_0RD0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17226_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LF_1RE0RD_0LA0RA_1LC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17226_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1RE_0RE0RD_1LF1RA_0LC0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17226_06 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD1LE_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17226_07 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD1RE_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17226_08 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LE_1RA0RB_0LA0RD_0LG---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17226_09 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LE_1RA0RB_0LA0RD_0LG---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17226_10 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LE_1RA0RB_0LA0RD_0LG---_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_17226_11 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0RA_0LE0RD_0LF0RE_1LB0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0LA_0RE0LD_0RF0LE_1RB0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17226_12 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RA_1LB0LE_0RF1RD_0RA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17226_13 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD---_1RE1RF_0LB1LE_0RD0RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17226_14 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RA_1LB---_0RA0LF_0RG0LE_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
