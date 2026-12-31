(* SBC7_17263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17263_00 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD0RB_1LE1RA_0LF1RF_0LA0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17263_01 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD0RB_1LE1RA_0LF1RF_0LA1LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17263_02 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD0RB_1LE1RA_0LF1RF_1RE0LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_03 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA0RF_0LA1LE_1RC1LA_1RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_04 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA0RF_0RC1LE_1RC1LA_1RG---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17263_05 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA0RF_1LE1LE_1RC1LA_1RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17263_06 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD---_0LE0RA_1RG1LF_0LB1LE_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD---_0RE0LA_1LG1RF_0RB1RE_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17263_07 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17263_08 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RA_1RE1LD_1RF1LB_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_09 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RD_0LE1LF_1RB1LC_0RA---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD0LD_0RE1RF_1LB1RC_0LA---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_10 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17263_11 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RE_0LE1RE_1RA0LF_0RE1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_12 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1LA_0LE0RA_1LA1LF_0LB1LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1RA_0RE0LA_1RA1RF_0RB1RE_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_13 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RA_0LE0RF_1RG1RC_0RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17263_14 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RA_0LE0RF_1RG1RC_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
