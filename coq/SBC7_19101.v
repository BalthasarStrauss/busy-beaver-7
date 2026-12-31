(* SBC7_19101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19101_00 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1LE1LD_1RA0LG_0RE0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1LD_1RE1RD_1LA0RG_0LE0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19101_01 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_1LE1RG_1RA1LC_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19101_02 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_1RE1LG_1RF0RE_0LA0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19101_03 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_1LE1LB_1RA0LG_0RE0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_1RE1RB_1LA0RG_0LE0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_19101_04 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_1LE1LB_1RA0LG_0RE1RA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_1RE1RB_1LA0RG_0LE1LA_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19101_05 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_0RE0LD_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19101_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_0RE0LG_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19101_07 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LD0RC_1LE---_1RA0LG_0RB0LC_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RD0LC_1RE---_1LA0RG_0LB0RC_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19101_08 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE0RD_1RC1LC_0LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE0LD_1LC1RC_0RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19101_09 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE0RD_1RC1LC_0LF0RA_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE0LD_1LC1RC_0RF0LA_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=1 *)
Lemma sbc7_19101_10 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LE1LD_0LC---_1LA0LF_1RG0RC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RE1RD_0RC---_1RA0RF_1LG0LC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19101_11 : ~halts (TM_from_str "1RB0RF_1LC0LA_0LF0LD_0LE0LE_1LF---_0RG0RC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_0RF0RD_0RE0RE_1RF---_0LG0LC_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19101_12 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LC_0RE1LG_0LB1RA_0RD---_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19101_13 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LC_0RE1LG_0LB1RA_0RD---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19101_14 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LC_0RE1LG_0LB1RA_0RD---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
