(* SBC7_12680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12680_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_0LE1LD_1RE1RB_1RB1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12680_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_1LE1RD_1RC0LF_0RG0LD_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F C B [0] [1] [1;0;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12680_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LE0LD_1RF1LB_0RB0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12680_03 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_0LE0LF_0LG1LB_0RC1LE_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12680_04 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LF_1RE1LB_1LC0RA_0RE1LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12680_05 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_0LE0LF_1LE0LF_1LB1LC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12680_06 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RB_1RE0LF_0LD1RB_1LD1RF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12680_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LB0LE_1LF1LE_0LC1LA_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1RB0RE_1RF1RE_0RC1RA_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_12680_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LE_0LG0LC_0RF1RE_1LG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12680_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_0RE0LD_0LF1LB_1LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12680_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LD_0RE0LD_1LF1RA_0LC0RG_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12680_11 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RG_0LE1RA_1LF0RG_1RE0LD_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12680_12 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LA0LE_1LF0RB_1LC0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RA0RE_1RF0LB_1RC0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12680_13 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LG0LE_1RD1LF_0LC0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RG0RE_1LD1RF_0RC0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=011110 d1a=- *)
Lemma sbc7_12680_14 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1RG_1RE0LD_0LF0RG_0LG1LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
