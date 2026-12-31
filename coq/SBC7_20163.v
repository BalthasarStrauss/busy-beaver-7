(* SBC7_20163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20163_00 : ~halts (TM_from_str "1RB1RD_1LC---_0RF0RD_1RC1RE_0LF0LC_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20163_01 : ~halts (TM_from_str "1RB1RD_1LC---_0RF0RD_1RC1RE_0LF0RC_1RA0LG_1LF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20163_02 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RA_1RE0LE_0RF1LG_1LD1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20163_03 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RA_1RE0LE_0RF1LG_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20163_04 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1LD_0LE0RG_1LF0LD_1LG1LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RD1RD_0RE0LG_1RF0RD_1RG1RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20163_05 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RA_0LE1RF_0LA1LE_0RC0RG_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20163_06 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RA_0LE1RF_0LA1LE_0RC0RG_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_20163_07 : ~halts (TM_from_str "1RB1RD_1LC---_1LG0LD_1LE1LE_1RF0RG_1RA0RE_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RG0RD_1RE1RE_1LF0LG_1LA0LE_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20163_08 : ~halts (TM_from_str "1RB1RD_1LC---_1LG0LD_1RE1LG_1RF1RC_1RA0RE_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20163_09 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LC_0RF0LE_0RA1LF_0LG0RE_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20163_10 : ~halts (TM_from_str "1RB1RD_1LC---_1RB1LD_0LE0RG_1LF0LD_1LG0LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LB1RD_0RE0LG_1RF0RD_1RG0RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20163_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0LD_0RE0RG_1LF1RC_0LC1LA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20163_12 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_0RE0RC_1RF0LG_0LG1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20163_13 : ~halts (TM_from_str "1RB1RD_1LC---_1RE1RA_0LE1RF_0LA1LE_0RC0RG_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20163_14 : ~halts (TM_from_str "1RB1RD_1LC---_1RF1LD_0LE0RG_1LF0LD_1LG1LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LF1RD_0RE0LG_1RF0RD_1RG1RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
