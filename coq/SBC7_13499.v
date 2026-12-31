(* SBC7_13499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13499_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1LC---_0LG1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13499_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1LC---_1LA1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13499_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1LE1RF_0LA0RD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13499_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1RC---_1LA0RF_1RC1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13499_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1RE---_1LA0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13499_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE0RG_0RA1LC_1LA0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13499_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA1LC_1LA0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13499_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RG_1RE---_0RA0RF_1RG0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_13499_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LE_1RG0RE_1LF1RB_1LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RE_1LG0LE_1RF1LB_1RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_13499_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LE_1RG0RE_1LF1RB_1LG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RE_1LG0LE_1RF1LB_1RG---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_13499_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1RC1LE_0LF0RE_0RA---_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1LC1RE_0RF0LE_0LA---_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13499_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RG_---1RE_1LF0RG_1RD1LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_13499_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RG_1RF1LE_1RA1RB_1RG1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F B [1] [1] [1;0] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13499_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LD_---1RE_1LF0RG_1RD1LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13499_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LG_---1RE_1LF0RG_1RD1LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
