(* SBC7_16853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16853_00 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RD_1RC1RE_1RF0LC_1LG1RF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16853_01 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1LC_1RE0LG_1RB0RF_0RD1RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RD1RC_1LE0RG_1LB0LF_0LD1LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16853_02 : ~halts (TM_from_str "1RB1RD_1LC---_1LF0RA_0LE0RE_1RG0LC_1LG1LF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16853_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RA0RD_1RE0LE_1LF1RF_0RC0LG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16853_04 : ~halts (TM_from_str "1RB1RD_1LC---_1RC1LD_0RE0LG_1RG0RF_0RA0LB_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16853_05 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0LD_0LE0RF_0RF0LB_1RG0LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LD0RD_0RE0LF_0LF0RB_1LG0RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16853_06 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_0RE0RC_1RF0LG_0LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_16853_07 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_1LA0RC_1LF0LE_1LG1LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_1RA0LC_1RF0RE_1RG1RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16853_08 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_1LE0RE_0LF0LC_0RC0LG_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16853_09 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1LD_0LE0RC_1LC0LD_0RD0RG_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16853_10 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16853_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16853_12 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16853_13 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16853_14 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LA1RC_0LE1RG_---1LF_0LG0RD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_0RA1LC_0RE1LG_---1RF_0RG0LD_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
