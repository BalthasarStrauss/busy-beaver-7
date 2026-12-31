(* SBC7_12884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12884_00 : ~halts (TM_from_str "1RB---_0LC0RC_1RF0LD_1LE0RG_1LF1LE_1RD1RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_01 : ~halts (TM_from_str "1RB---_0LC0RD_0LE1RD_0RE1RA_1LF0RG_1RG0LF_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12884_02 : ~halts (TM_from_str "1RB---_0LC0RD_0LF0RD_1RE1LB_1LC1RG_1LD0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF0LD_1LE1RB_1RC1LG_1RD0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12884_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LC1RD_1LE0RF_1RG0LF_0LE1RB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12884_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LB1LE_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RB1RE_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010000 d1=110000 d1a=1 *)
Lemma sbc7_12884_05 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_1RE0LA_0RF1LE_1RG0LD_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_1LE0RA_0LF1RE_1LG0RD_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;1;0] [0] [0;1;0;0;0;0] [1;1;0;0;0;0] [0;1;0;0;1;0] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_06 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LA_0RE0LF_1LB1RB_0LG0RE_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD1RA_0LE0RF_1RB1LB_0RG0LE_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12884_07 : ~halts (TM_from_str "1RB---_0LC0RD_1LE0LD_1RE0LG_1RF0RG_1RC0RA_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_12884_08 : ~halts (TM_from_str "1RB---_0LC0RD_1LG0LD_0RE0RA_1RF1RC_0RB1RG_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12884_09 : ~halts (TM_from_str "1RB---_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1RA1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_10 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0LG1RA_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE0LD_1LB1RG_0RE---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE0LF_1LB1RG_0RE0LF_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE0LF_1LB1RG_0RE1RA_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12884_14 : ~halts (TM_from_str "1RB---_0LC0RE_1LA0RD_0RE1RF_1LF1RG_0LG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
