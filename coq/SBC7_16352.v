(* SBC7_16352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC1RF_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16352_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LE1RF_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16352_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1LA_1LC0RD_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0LB1RA_1RC0LD_1RG---_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1RF_1RC---_0RG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1RF_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1RF_1RC---_0RG1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RC1RF_1RC---_0RG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RC1RF_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16352_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RE1RF_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16352_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LA0RG_1RD---_0RC1RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LA0RG_1RD---_0RC1RD_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LA0RG_1RD---_0RC1RD_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16352_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LA0RG_1RD---_0RG1RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16352_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LA0RG_1RD---_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16352_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_1LA0RG_1RD---_0RG1RD_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
