(* SBC7_12764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12764_00 : ~halts (TM_from_str "1RB---_0LC0RC_1RF0LD_1LE0RG_1LF1LE_1RG1RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12764_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LB1LE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RB1RE_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12764_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LB1LE_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RB1RE_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LG1LA_0LE0RF_1RF0LC_1LB1RB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RG1RA_0RE0LF_1LF0RC_1RB1LB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12764_04 : ~halts (TM_from_str "1RB---_0LC0RD_1RB1RD_1LE0RF_1RG0LF_0LE1RB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_05 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_06 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE0LF_1LB1RG_0RE1LF_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_07 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_0RE1RF_1LF1RC_0LC---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12764_08 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LD_1RB0LF_1RD0RG_0LG1LC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_09 : ~halts (TM_from_str "1RB---_0LC0RE_1RB0LD_1LC0RB_1RF1LD_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12764_10 : ~halts (TM_from_str "1RB---_0LC0RE_1RD0LB_1RA1LG_1LF0RF_0LB1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12764_11 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1LB1RB_0RF0RC_1LB0RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_12 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1RE0LE_0RF1LC_1LC1RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12764_13 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LD0RE_0RF0LF_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12764_14 : ~halts (TM_from_str "1RB---_0LC0RF_0LE1RD_0RE0LC_1RF1LC_0RG0LD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
