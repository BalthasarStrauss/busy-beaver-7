(* SBC7_14463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14463_00 : ~halts (TM_from_str "1RB0RA_0LC---_1RF0LD_1RE0LG_0RC0RG_1LD0LA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC---_1LF0RD_1LE0RG_0LC0LG_1RD0RA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14463_01 : ~halts (TM_from_str "1RB0RA_0LC0LA_---1LD_1LE0LG_1RF0LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RA_---1RD_1RE0RG_1LF0RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14463_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0LA0LD_1RE1LG_0RF---_0RG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RB_0RA0RD_1LE1RG_0LF---_0LG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14463_03 : ~halts (TM_from_str "1RB0RA_0LC0LB_0LA0LD_1RE1LG_0RF---_0RG1LC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RB_0RA0RD_1LE1RG_0LF---_0LG1RC_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14463_04 : ~halts (TM_from_str "1RB0RA_0LC0LC_1RA1RD_0RE---_1LF1RC_0LG0LB_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14463_05 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RF1RD_1LE1RG_1RA0LD_1RE1LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14463_06 : ~halts (TM_from_str "1RB0RA_0LC0RD_---1RD_1LE1RF_1RA0LF_0LG1LC_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14463_07 : ~halts (TM_from_str "1RB0RA_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD1RB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14463_08 : ~halts (TM_from_str "1RB0RA_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD1RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14463_09 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RD1RD_1LE0LD_1RA1LC_1RG---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14463_10 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA0LD_1LE---_0LB1LF_1RG1LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RA0RD_1RE---_0RB1RF_1LG1RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14463_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA1RD_1LE0LD_1RA0LD_1RG---_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14463_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1RA0LE_0RB0LE_1RG---_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14463_13 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LE0RD_1LB---_1LF0LD_1RG1RC_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14463_14 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1LF1LG_0RE---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1RF1RG_0LE---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
