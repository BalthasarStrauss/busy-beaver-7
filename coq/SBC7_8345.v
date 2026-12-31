(* SBC7_8345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=0 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_8345_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RF0LD_1LE0RC_1LC0LG_0RA0RD_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LF0RD_1RE0LC_1RC0RG_0LA0LD_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_8345_01 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LB0RE_0RF1LD_0RG1RA_1RD1RF") c0.
Proof. solve_sbc7_vm 25000%N 4%nat D G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8345_02 : ~halts (TM_from_str "1RB---_0LC1RB_1LF0RD_1RE0LC_1LD1LB_1LD0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RF0LD_1LE0RC_1RD1RB_1RD0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8345_03 : ~halts (TM_from_str "1RB---_0RC0LA_1RD1LG_1LD1LE_1LF0LG_0LB0LE_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1LD1RG_1RD1RE_1RF0RG_0RB0RE_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8345_04 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LE_1RC1LF_0RA1RD_1LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RE_1LC1RF_0LA1LD_1RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8345_05 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0RE_0RE1LA_1RF0LC_1LD1RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD0LE_0LE1RA_1LF0RC_1RD1LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat G E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8345_06 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LC1RE_1RG0RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat E F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=11 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_8345_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LG_1RE1RB_1RF1LC_0LE0RD_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [1;0] [1;1] [1;0] [1;1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8345_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0RC_0LG1RE_0RF0LB_1LD0LA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RA0LC_0RG1LE_0LF0RB_1RD0RA_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8345_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0LD_0RE1LE_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7_vm 25000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=4 qL=10 qR=11 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_8345_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_1RG0RE_1RF0LB_0RB0RD_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_1LG0LE_1LF0RB_0LB0LD_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 4%nat F C B [1;0] [1;1] [0;0;1] [1;1] [1;0;0;1;1;1] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=00 qR=11 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8345_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LG_0LC1RA_0LE1RD_1LC0LE") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat G B E [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=10 qR=11 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_8345_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1RD_1RG0RB_1RD0LF_1LC0LB_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1;0] [1;1] [0;0;1] [1;1] [1;0;0;1;1;1] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8345_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RG_0RF0LB_1LD0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8345_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RB1LD_1LE0LG_0LB0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LB1RD_1RE0RG_0RB0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.
