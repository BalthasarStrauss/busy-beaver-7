(* SBC7_14550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14550_00 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RE0LD_1LC1RD_1LC0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14550_01 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RE0LD_1LC1RD_1LC1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14550_02 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RE0LD_1LC1RD_1RB0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14550_03 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RE0LD_1LC1RD_1RB1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14550_04 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RE0LD_1LC1RE_1LC0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_05 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RE1LD_1LB1LF_0RD0LB_0RA---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LG_1LE1RD_1RB1RF_0LD0RB_0LA---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14550_06 : ~halts (TM_from_str "1RB0RB_0RC---_0LD1LD_0RE1LF_1RC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14550_07 : ~halts (TM_from_str "1RB0RB_0RC---_0LD1RA_1RE0LG_0RF0RC_1LC1RD_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_08 : ~halts (TM_from_str "1RB0RB_0RC---_0RD1LE_1LB1RF_0LF1RA_1RG0LC_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_09 : ~halts (TM_from_str "1RB0RB_0RC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_10 : ~halts (TM_from_str "1RB0RB_0RC---_0RD1RE_1LE1RF_0LF1RA_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14550_11 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LF_0LE0RA_1RF0LF_0RG1LD_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_12 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0LB_1RF0LF_0RC1LG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_13 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0LF_1RF0LF_0RC1LG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14550_14 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0LG_1RF0LF_0RC1LD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
