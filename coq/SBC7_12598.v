(* SBC7_12598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF1RD_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RG1LD_0RA---_0LF1LC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_0LG1RD_0LA---_0RF1RC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_02 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1RD_0RB1LA_1RD0LE_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12598_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA0RC_1LA1RD_1RG1LE_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1LB_1RF1RC_1LF0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1RB_1LF1LC_1RF0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_12598_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RD_0LA0RG_1LF---_1LC0LD_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LD_0RA0LG_1RF---_1RC0RD_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA1RF_0RC0LB_0RG1RB_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12598_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0LF0LE_0RB1RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12598_08 : ~halts (TM_from_str "1RB0LE_0RC0LB_0LD0RB_1RE0LA_0RF0LG_1LC1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_09 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_0LA0RE_0RC1RG_0RD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_10 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA1RE_1RC1RC_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_12 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RE_0RC1RG_0RD0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=11100 d1=11110 d1a=- *)
Lemma sbc7_12598_13 : ~halts (TM_from_str "1RB0LE_0RC0LF_0RD1RG_1RE1RB_0LB1RA_1RD1LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0] [0] [0;1;0;0] [0] [1;1;1;0;0] [1;1;1;1;0] [0;1;1;0;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12598_14 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RG_0RC1RD_0RE0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
