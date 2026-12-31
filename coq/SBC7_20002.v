(* SBC7_20002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_20002_00 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1LC0RA_0LF1LF_1LA0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20002_01 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RD0LF_0RE0RG_0LA1RC_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20002_02 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RD0LF_0RE0RG_0LF1RC_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20002_03 : ~halts (TM_from_str "1RB1RA_1LC---_0LA0RD_0RG1LE_0LF0RC_1RD0LA_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20002_04 : ~halts (TM_from_str "1RB1RA_1LC---_0LC0RD_1RG0LE_1LF1RC_1LD0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0RC0LD_1LG0RE_1RF1LC_1RD0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20002_05 : ~halts (TM_from_str "1RB1RA_1LC---_0LE0RD_0RG1LE_1RD0LF_0RC0LA_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20002_06 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_0RC0LA_0RG1LF_1RE0LF_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20002_07 : ~halts (TM_from_str "1RB1RA_1LC---_1LE0RD_0RG1LE_0LF0RC_1RD0LA_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20002_08 : ~halts (TM_from_str "1RB1RA_1LC---_1LF0RD_1RG1LE_0RE0LC_0RA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20002_09 : ~halts (TM_from_str "1RB1RA_1LC---_1RD0RD_0RG1LE_0LF0LC_0RC0LA_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20002_10 : ~halts (TM_from_str "1RB1RA_1LC---_1RF0LD_0RE0LA_0LC0RF_0RG1LC_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20002_11 : ~halts (TM_from_str "1RB1RA_1LC---_1RF0LD_0RE0LA_0LC0RF_0RG1RC_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20002_12 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RA_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20002_13 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RA0LD_0LE1RE_0RF1LB_1RG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RC_1LA0RD_0RE1LE_0LF1RB_1LG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20002_14 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LF0RD_0LA1RE_0RB0LC_1LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RD_0RF0LD_0RA1LE_0LB0RC_1RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
