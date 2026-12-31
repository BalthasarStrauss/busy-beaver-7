(* SBC7_19542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19542_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1LE_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19542_01 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19542_02 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19542_03 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19542_04 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF0LD_1LE---_1LF1RG_1RG0RA_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_19542_05 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD0LD_1RE0LG_0LF1RF_---1RA_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19542_06 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RD0LC_0LA0RE_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19542_07 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RD0RC_1LE1RA_1RD0LF_1LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LD0LC_1RE1LA_1LD0RF_1RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19542_08 : ~halts (TM_from_str "1RB1LC_1RC---_0LC1LD_1RD1RE_0RG0LF_0LD1LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19542_09 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0LF_0RE1RD_0LF1RF_1RG0RB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19542_10 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0LF_1RG1LE_1LC0RC_0RD0LC_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0RD0RF_1LG1RE_1RC0LC_0LD0RC_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19542_11 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0LG_1LF0RE_1RD1LE_0LB1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0RD0RG_1RF0LE_1LD1RE_0RB1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_19542_12 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1LC_0RE0LA_1RF0LG_0RG1RE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19542_13 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RF_0LA0LE_0RD1LD_1RG0LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19542_14 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1RF_0LA0LE_0RE1LD_1RG0LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
