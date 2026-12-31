(* SBC7_16376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_00 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_1LE0RB_0RB1RB_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_1RE0LB_0LB1LB_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_01 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RE_1RE---_0LA1LB_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LE_1LE---_0RA1RB_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_02 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD1RE_0LE0RG_1RB0LF_0RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_16376_03 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0RG_1LE1RB_1LA1LD_1RC---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD0LG_1RE1LB_1RA1RD_1LC---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_04 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1LA_0LE0RD_0RC1RF_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1RA_0RE0LD_0LC1LF_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16376_05 : ~halts (TM_from_str "1RB1LF_0RC0LB_0RD0RG_1RE1RA_0LA0LA_0LE1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16376_06 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD1RA_1RE---_1LD1LF_1LB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD1LA_1LE---_1RD1RF_1RB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B F [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_07 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD1RD_0RE---_1LF0LE_0LA1RG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_08 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD1RD_0RE0RG_1LF0LE_0LA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16376_09 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD---_1RE1RF_0LA0RB_0RG0LE_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16376_10 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD0RG_1LE1RA_0LA0RA_0LE1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_16376_11 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD0RG_1LE1RA_0LA1RA_0LB0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_12 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD1RG_0RE0LD_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16376_13 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD1RG_0RE1RE_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16376_14 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD1RG_1RE---_1LE0RA_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
