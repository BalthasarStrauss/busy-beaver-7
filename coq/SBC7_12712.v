(* SBC7_12712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12712_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RA0LF_1LD0LF_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12712_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_12712_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0RD_0LF1LC_1RA0LG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_12712_03 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LE_0RE0LG_1RF1RB_1LD0LB_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_12712_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RE_0RC1LF_1LD0RG_0LG1LA_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12712_05 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_0RE1LD_1RF0LG_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12712_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LG_0RE0LE_1RF1LA_1LC1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RG_0LE0RE_1LF1RA_1RC1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12712_07 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LG_1RE1LG_1LF1RA_1RA0LC_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12712_08 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LF_0RE0LG_1LF1RA_0LC0RD_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12712_09 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_0LE0RF_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12712_10 : ~halts (TM_from_str "1RB---_0RC0RF_0LD---_0RE0LG_1LA0RG_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12712_11 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE1RG_1RC0LD_1RB1RG_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12712_12 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1RC0LE_1LD1RE_1RB1RG_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12712_13 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LF_1RE1LB_1LC1RA_0LG0LB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12712_14 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LG_0RE1LF_1LA0LC_1LG1LD_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RG_0LE1RF_1RA0RC_1RG1RD_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
