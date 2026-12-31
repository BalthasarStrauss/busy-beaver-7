(* SBC7_19932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19932_00 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD1RC_1LE0RB_0RA1LG_0LE---_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19932_01 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD0RA_0LF0LE_---0LC_1RF0RC_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19932_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RA_0LG0LE_---1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19932_03 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RA_1RA0LE_---1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19932_04 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RA_1RE0LE_---1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=010101 d1=000101 d1a=- *)
Lemma sbc7_19932_05 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RG_1RF0LE_0LC1LD_1LA1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LG_1LF0RE_0RC1RD_1RA1LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1] [1] [0;1;0;1;0;1] [0;0;0;1;0;1] [1;1;1;1;1;1] (@nil Sym) [0;1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19932_06 : ~halts (TM_from_str "1RB1LF_1RC1RC_0LD0LF_1LA0RE_1RD1LE_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_0RD0RF_1RA0LE_1LD1RE_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19932_07 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LF_1LE0LD_0LA0RE_0LB1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RF_1RE0RD_0RA0LE_0RB1LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19932_08 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0RA_1RE0LD_0LA0LC_1LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0LA_1LE0RD_0RA0RC_1RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19932_09 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0RA_1RE0LD_0LA0LC_1LE0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0LA_1LE0RD_0RA0RC_1RE0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19932_10 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD---_1RE1RG_1LA0RD_0RG1LF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19932_11 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD0LC_0LE1RG_1LA0LB_1LC0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD0RC_0RE1LG_1RA0RB_1RC0RB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19932_12 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RB_0RE0RC_0LF---_0LA0RG_1LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19932_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_0LD---_1LA0RE_1RD1RG_0RG1LF_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19932_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LD_1LE1RB_0LA1RG_0LB0RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
