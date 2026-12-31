(* SBC7_19180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19180_00 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF1RD_1LE0RF_1RA0LB_0LD---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19180_01 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA0RB_1RE---_1LF0RF_0RB0LA_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_19180_02 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LF1LA_0LE0RB_1LB---_1RA0LB_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_1RF1RA_0RE0LB_1RB---_1LA0RB_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_19180_03 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LF1LA_0LE1LF_1LB---_1RA0LB_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_1RF1RA_0RE1RF_1RB---_1LA0RB_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19180_04 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LF1LD_0LE1RA_0RF1LB_1RD0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19180_05 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LF1LD_0LE1RA_0RF1LB_1RD0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19180_06 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19180_07 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RD0LD_0RE1LB_1LC1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19180_08 : ~halts (TM_from_str "1RB0RG_0LC0RD_1RE1LD_0LB1RA_1RF0LB_0RD1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19180_09 : ~halts (TM_from_str "1RB0RG_0LC0RE_0LD1LB_1RA1LD_0RA1RF_1LD---_0LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19180_10 : ~halts (TM_from_str "1RB0RG_0LC0RE_0LD1LB_1RA1LD_0RA1RF_1LD---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19180_11 : ~halts (TM_from_str "1RB0RG_0LC0RE_0LE0RD_1LB---_1RC1LF_1RA1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19180_12 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD0RD_1LA0LG_1LF0RA_1LC---_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1RD0LD_1RA0RG_1RF0LA_1RC---_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19180_13 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_0RC0LE_1RA1LF_0RF0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19180_14 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RA0LE_1RA1LF_0RF0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
