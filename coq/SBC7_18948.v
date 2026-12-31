(* SBC7_18948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18948_00 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LA_0LE0LC_1LG0RF_1RE1LG_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RA_0RE0RC_1RG0LF_1LE1RG_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_01 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RB_1RG0LF_0RC0LB_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_02 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RB_1RG0LF_0RC0LF_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_03 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RB_1RG0LF_0RC0LG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_04 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RG_1RG0LF_0RC0LB_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_05 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RG_1RG0LF_0RC0LF_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_06 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RE_0LE0RG_1RG0LF_0RC0LG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_07 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC0LF_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_08 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_0LE0RF_1RB0LF_0RC0LF_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_09 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_0LE0RF_1RB1RC_0RC0LC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_10 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_0LE0RF_1RF0LF_0RC0LF_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_11 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RG_0LE0RF_1RF1LD_0RC0LC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18948_12 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18948_13 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RF_1LE1RA_1LC0LF_0LF0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18948_14 : ~halts (TM_from_str "1RB0RD_0RC0LB_1LD---_1LE1RG_1RF0LF_0RA1RD_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
