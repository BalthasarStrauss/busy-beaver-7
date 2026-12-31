(* SBC7_14785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14785_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_1RE0LF_0LD0RF_0RA1LG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011101 d1=000101 d1a=- *)
Lemma sbc7_14785_01 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LE_1LC0RA_1LG1RF_1LC0LF_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [1] [0] [1] [0] [0;1;1;1;0;1] [0;0;0;1;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14785_02 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RG_0LE0RC_1LE0LF_0LA1RE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14785_03 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LD0LF_1RF1LE_1RF1LC_0RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RA_1RD0RF_1LF1RE_1LF1RC_0LA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14785_04 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA---_0RG1LE_0LF0RA_1RD0RC_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14785_05 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA---_0RG1LE_0LF0RA_1RD0RC_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14785_06 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA---_0RG1LE_0LF0RA_1RD0RC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14785_07 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA0LF_0RE1RD_1LE1LC_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RA0RF_0LE1LD_1RE1RC_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14785_08 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LA0LF_0RE1RD_1LE1LC_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RA0RF_0LE1LD_1RE1RC_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14785_09 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD---_0RG0LE_1RG1RF_0LB1RE_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14785_10 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD0LA_1RE0LE_0RF0LB_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14785_11 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD0LA_1RE0LE_0RG1RF_0LB---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_14785_12 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD0RA_0LA1LE_0LG0LF_1LE1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD0LA_0RA1RE_0RG0RF_1RE1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14785_13 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_1RG1LE_1LG0LF_0RB---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0RA_1LG1RE_1RG0RF_0LB---_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14785_14 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0RA_1LE1RD_1RG1LF_1LG0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.
