(* SBC7_12707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12707_00 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1LC0LA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12707_01 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RD0LA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12707_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RA1LD_1LB0LF_0RG0RF_1LB0RA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12707_03 : ~halts (TM_from_str "1RB---_0LC1RF_0LF1LD_0LE1LF_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12707_04 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12707_05 : ~halts (TM_from_str "1RB---_0LC1RF_1RF0LD_0LE0RG_1LF1LB_1LG0RD_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LF0RD_0RE0LG_1RF1RB_1RG0LD_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12707_06 : ~halts (TM_from_str "1RB---_0LC1RG_0LE0RD_1LB1RB_1RF0RD_1RA1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_12707_07 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RC_1LE0LB_1RF0RB_0RA0RF_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12707_08 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RD_0LE0RB_1LA1LF_1LB0LB_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RD1LD_0RE0LB_1RA1RF_1RB0RB_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12707_09 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LE0RB_0RF1LB_1LB1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12707_10 : ~halts (TM_from_str "1RB---_0LC1RG_1RA0LD_0LC0LE_0RF1RE_1LD0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12707_11 : ~halts (TM_from_str "1RB---_0LC1RG_1RE1LD_0LE0RF_0RF0LG_1LG0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LE1RD_0RE0LF_0LF0RG_1RG0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12707_12 : ~halts (TM_from_str "1RB---_0RC---_1LD0RF_0LE0LG_0RF1LC_0LA0RG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD0LF_0RE0RG_0LF1RC_0RA0LG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12707_13 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0LC_0RG1LF_0LE0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12707_14 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RG_0LE0RB_1RC0LF_0RC1RD_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
