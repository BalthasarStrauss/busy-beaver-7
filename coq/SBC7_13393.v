(* SBC7_13393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13393_00 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_0RE0LE_0RG1LB_0RG0RE_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13393_01 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1LE0RG_0LC0LB_0RD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF1RD_1RE0LG_0RC0RB_0LD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13393_02 : ~halts (TM_from_str "1RB0LC_0LC---_1RG1LD_0LE1LC_1RF0LB_1LA0RC_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LG1RD_0RE1RC_1LF0RB_1RA0LC_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_03 : ~halts (TM_from_str "1RB0LC_0LC0LA_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_04 : ~halts (TM_from_str "1RB0LC_0LC0LA_0LG1LD_0RE---_1LF0RF_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RA_0RG1RD_0LE---_1RF0LF_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13393_05 : ~halts (TM_from_str "1RB0LC_0LC0LD_0RF1RD_0LE---_1LG0RF_1RE0RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RD_0LF1LD_0RE---_1RG0LF_1LE0LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13393_06 : ~halts (TM_from_str "1RB0LC_0LC0LD_1LA0RD_0RE1LF_1RC---_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RD_1RA0LD_0LE1RF_1LC---_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_07 : ~halts (TM_from_str "1RB0LC_0LC0LD_1RD1LB_0RE1LF_1RA1RC_---0RG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_08 : ~halts (TM_from_str "1RB0LC_0LC0LD_1RD1LB_0RE1LF_1RA1RC_0LG0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13393_09 : ~halts (TM_from_str "1RB0LC_0LC0LD_1RE1LA_1RG0LE_1LC0RF_1RD---_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RD_1LE1RA_1LG0RE_1RC0LF_1LD---_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_10 : ~halts (TM_from_str "1RB0LC_0LC0LF_0RD1LB_0LE0RF_1RD1RF_0RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_11 : ~halts (TM_from_str "1RB0LC_0LC0LF_0RD1LB_0LE0RF_1RF---_0RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_12 : ~halts (TM_from_str "1RB0LC_0LC0LF_0RD1LB_0LE0RF_1RF1RC_0RG---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_13 : ~halts (TM_from_str "1RB0LC_0LC0LF_0RD1LB_0LE1RD_1RF0RF_0RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13393_14 : ~halts (TM_from_str "1RB0LC_0LC0LF_0RD1RD_0LE0RF_1RF1LB_0RG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
