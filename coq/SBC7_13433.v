(* SBC7_13433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13433_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE1RB_1LF1LE_0RC1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13433_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE1RF_1LF1LE_0RC1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13433_02 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13433_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RA_0LE1RF_1RB1LF_1LE0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;1] [1] [1;1;0;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13433_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RA_0LE1RF_1RC1LF_1LE0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;1] [1] [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13433_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RF_0LE0RA_0LF0LF_1RG1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13433_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RF_0LE0RA_0LF0RD_1RG1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13433_07 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LF_1RE0RA_1LA1RC_1LC1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13433_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0RF_1RE0RA_1LA0RA_0LF0LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [1] [0] [0;0] [0] [1;0;1;0] [1;1;1;0] [0;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13433_09 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RE_0RD1LE_0LF0LG_1RB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LE_0LD1RE_0RF0RG_1LB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13433_10 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE---_1RB0LF_1RG0LA_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13433_11 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE0LG_0RF1LC_0LA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE0RG_0LF1RC_0RA1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13433_12 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE0LG_1RB1LC_0LE1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE0RG_1LB1RC_0RE1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13433_13 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE1LG_0RF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE1RG_0LF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13433_14 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0RF_0LE1LG_1RB1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0LF_0RE1RG_1LB1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
