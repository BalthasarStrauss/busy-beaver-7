(* SBC7_16761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16761_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RE0LD_---1LE_1LB0LC_1LG1RF_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_0LE0RD_---1RE_1RB0RC_1RG1LF_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16761_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RF0LD_0RE0LD_1LB0RC_1RG1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=110100 d1=010100 d1a=01 *)
Lemma sbc7_16761_02 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB0LE_1LD0LB_1RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G A [1] [0] [1;0] [0] [1;1;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_16761_03 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG0RD_1LB1LE_1RE0LD_1RD1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16761_04 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD0LD_1LG1LE_1LB0LC_0RD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RD0RD_1RG1RE_1RB0RC_0LD1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16761_05 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD1LC_0LE0LB_1RC---_1RG0LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RD1RC_0RE0RB_1LC---_1LG0RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16761_06 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD1LC_1LE0RF_0LB---_1RG1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RD1RC_1RE0LF_0RB---_1LG1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16761_07 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA1LD_1RE0LD_0LC0RA_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16761_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE0LD_0LF1LE_1LC0RA_0RE0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16761_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE0LD_1LC1LD_1LC0RA_0RE0LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16761_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE0LD_1LC1LE_1LC0RA_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16761_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE0LD_1LC1LE_1LC0RA_0RE0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16761_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE1LD_0LC0LE_0RA1LG_0LD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16761_13 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RF1LD_---0LE_1RC1LE_0LC1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16761_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RG1LD_0LC0LE_0RA0RE_0LD---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
