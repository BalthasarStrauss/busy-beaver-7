(* SBC7_20179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20179_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RF_---1LE_1RG0LF_1RB1LA_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_20179_01 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RF_0RG1LE_1RA0LF_1RB1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20179_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RA_0LE1LE_1LB0RF_1LG0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20179_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_0RD0RF_1RG1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20179_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_1LB0RF_1RG1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20179_05 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_0RE0LG_1LF1LE_1LB0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_0LE0RG_1RF1RE_1RB0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20179_06 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_0LG1LD_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_0RG1RD_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20179_07 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_0LG1LD_0RD0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_0RG1RD_0LD0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20179_08 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_0LG1LD_0RE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_0RG1RD_0LE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20179_09 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_1RG0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_1LG0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20179_10 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RG_1RE0LF_1LD0RB_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20179_11 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RG_1RE0LF_1LD0RB_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20179_12 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LD0RA_0LF0RE_1LD1RG_1LB0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20179_13 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD---_1RF1RB_0LD1LD_0RG1LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20179_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LA0RG_1RE0LF_1LD0RB_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
