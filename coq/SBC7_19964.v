(* SBC7_19964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19964_00 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LA_0RE---_1LG1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19964_01 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LA_0RE---_1LG1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19964_02 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0RF_0RE0RD_0LA1RC_0LE---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19964_03 : ~halts (TM_from_str "1RB1LG_1LB0RC_1RF1LD_0LE1RG_1LA0RG_---1RD_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19964_04 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LG_0RF1RE_0LF0LF_0LA0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1LD1RG_0LF1LE_0RF0RF_0RA0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19964_05 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LG_0RF1RE_1RF0LF_0LA0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1LD1RG_0LF1LE_1LF0RF_0RA0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19964_06 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0RE_0LF0RG_0RB0LB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0LE_0RF0LG_0LB0RB_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19964_07 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0RE_1LE0RF_0RC0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0LE_1RE0LF_0LC0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19964_08 : ~halts (TM_from_str "1RB1LG_1LC---_0RD1LD_1RE0LG_0RA1RF_0RC0LC_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19964_09 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_0LA1RC_1LF1RC_0LA0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_0RA1LC_1RF1LC_0RA0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_19964_10 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_0RC1RC_1RF1RA_0LA0RG_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19964_11 : ~halts (TM_from_str "1RB1LG_1LC---_0RG0LD_1RE0LA_0RF---_0LA1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19964_12 : ~halts (TM_from_str "1RB1LG_1LC---_0RG0LD_1RE0LA_0RF---_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19964_13 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19964_14 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_0RF0LE_0LA1RD_1LE0RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_0LF0RE_0RA1LD_1RE0LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
