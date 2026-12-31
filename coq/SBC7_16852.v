(* SBC7_16852.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16852) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_16852_00 : ~halts (TM_from_str "1RB1RD_1LC---_0LE1LD_0LE0RG_1LF0LD_1LG1LB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0RE1RD_0RE0LG_1RF0RD_1RG1RB_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16852_01 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0LD_1RE1LC_1RA1RF_1RG1RB_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_02 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0RA_1LE0RE_0RG0LC_1RA0LA_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_03 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0RA_1LE0RE_1RG0LC_1RA0LA_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_04 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0RA_1LE0RG_0LG0LC_1RA0LA_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_05 : ~halts (TM_from_str "1RB1RD_1LC---_0LF0RA_1LE0RG_1LD0LC_1RA0LA_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_06 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RA_1LE0RE_0RF0LE_0LC1RB_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_07 : ~halts (TM_from_str "1RB1RD_1LC---_0LG1RD_0RE1LD_1RG0RF_0RA0LB_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_08 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LC_0RF0LE_0RA1LF_0LG0RE_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_09 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LC_0RF0LE_0RA1LF_0LG0RE_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16852_10 : ~halts (TM_from_str "1RB1RD_1LC---_0RA1LC_0RF0LE_0RC1LF_0LG0RE_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16852_11 : ~halts (TM_from_str "1RB1RD_1LC---_0RF0RD_1RC1RE_0RB0LC_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16852_12 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RA_1RE0LE_0RF0LE_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16852_13 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RA_1RE1LG_0RF0LF_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16852_14 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RD_1RC1RE_1LF0LC_1LG1RF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
