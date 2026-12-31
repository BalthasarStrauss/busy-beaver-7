(* SBC7_16868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16868_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF1LD_0RE---_0LB0LE_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16868_01 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA0LD_0LE0LG_1LF---_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16868_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA0LD_0LE0LG_1LF---_1RG1RB_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16868_03 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0LE---_1RC0LC_1RG0RF_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16868_04 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA0RD_1LA0LE_0LF1LG_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RA0LD_1RA0RE_0RF1RG_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16868_05 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA1LD_1RE0RF_1LD1RA_---0LB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16868_06 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LF1RD_0LF1RE_1LF0RA_1RE0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16868_07 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1LA1RE_0RC0RF_1RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16868_08 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1LA1RE_0RC0RF_1RD0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16868_09 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1LA1RE_0RC0RF_1RE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16868_10 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1RE1RE_0RC0RF_1RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16868_11 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF1LD_0RE1RG_---0LB_0LB0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16868_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF1LD_0RE1RG_---0LB_1LD0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16868_13 : ~halts (TM_from_str "1RB1RD_1LC1LA_---0LD_1LE1RF_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_---0RD_1RE1LF_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16868_14 : ~halts (TM_from_str "1RB1RD_1LC1LA_0LE0LD_1LB0LF_1RA0LG_0RB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_0RE0RD_1RB0RF_1LA0RG_0LB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
