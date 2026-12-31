(* SBC7_12705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_00 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0RD_1LC---_0RF0LE_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_01 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB---_0RF0LF_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_02 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB0RD_0RF0LD_1LC1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_03 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12705_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LD0RC_1LE0LA_1RB1LC_1RE1LG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RD0LC_1RE0RA_1LB1RC_1LE1RG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_05 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0RE0LB_1LA0RC_1LC0LA_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_0LE0RB_1RA0LC_1RC0RA_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12705_06 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LE1LB_1LA1LB_0LD1RG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_1RE1RB_1RA1RB_0RD1LG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12705_07 : ~halts (TM_from_str "1RB---_0LC0RF_0RE0LD_1LE1LB_1LA1LB_1LG1RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LE0RD_1RE1RB_1RA1RB_1RG1LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12705_08 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG1LC_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12705_09 : ~halts (TM_from_str "1RB---_0LC0RF_1RG0LD_0LE1RC_1LA1LB_1LC1RA_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LG0RD_0RE1LC_1RA1RB_1RC1LA_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12705_10 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LD_0LA1LF_1LG1LB_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RD_0RA1RF_1RG1RB_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RD_1LB1RF_0RB1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0RD_1LE1LA_1LC0RA_0RA1LB_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_13 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1LA_1LF0LB_1LB0RB_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1RA_1RF0RB_1RB0LB_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12705_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1LA_1LF0LB_1LB0RB_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1RA_1RF0RB_1RB0LB_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
