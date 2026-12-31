(* SBC7_12975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12975_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1RE0RA_1LF1LF_0RD0LG_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12975_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA1RB_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12975_02 : ~halts (TM_from_str "1RB---_1LC1RF_1RE1LD_1RC0LB_1LG0RA_0RD0RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12975_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0LD_1LE1LA_0RD0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LF0RD_1RE1RA_0LD0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12975_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RG0LD_1LE0RB_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LG0RD_1RE0LB_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12975_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LB_1RF0LF_0RB1RB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12975_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LC_1RF0LF_0RB1RC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12975_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1LE_1RD0RF_1LE0LB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12975_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RE0LB_1RF0LG_0RB0LC_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12975_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0RB0LB_0RF0RD_1RD0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12975_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LE1LC_1RA0RF_0RB0LD_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12975_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_1RC1RF_0LF1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12975_12 : ~halts (TM_from_str "1RB---_1RC0LA_0RD1LG_1LD1LE_0LG0LF_1LE0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_0LD1RG_1RD1RE_0RG0RF_1RE0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12975_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD1LE_0LG0RE_1RF0LD_1LG1RC_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD1RE_0RG0LE_1LF0RD_1RG1LC_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12975_14 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LG_1LF1RA_1LD1RF_0LF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
