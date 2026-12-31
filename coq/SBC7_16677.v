(* SBC7_16677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16677_00 : ~halts (TM_from_str "1RB1RC_0LA1LG_0LD1RF_1RF1LE_1LC0RC_0RE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_0RD1LF_1LF1RE_1RC0LC_0LE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16677_01 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1RE_1LE1RA_0LF---_0RB0LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16677_02 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1RE_1LE1RA_0LF---_1RB0LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16677_03 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1RE_1LE1RA_0LF---_1RC0LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16677_04 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1RE_1LE1RF_0LF---_0RB0LC_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16677_05 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_0RE0LF_1LF1LB_0LB0RC_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD---_0LE0RF_1RF1RB_0RB0LC_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16677_06 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_1LE0RA_1LF0LE_1RG0LE_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16677_07 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0LB_1LE0RC_---0LF_0LG1LA_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD0RB_1RE0LC_---0RF_0RG1RA_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_16677_08 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0RE_1LE1LF_1RG0LD_1LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_16677_09 : ~halts (TM_from_str "1RB1RC_0LA1RA_0RD---_1LE0RF_0LF1RF_1RA0LG_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16677_10 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LD1LE_0LF0LG_1LA0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LB_0LD---_1RD1RE_0RF0RG_1RA0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16677_11 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16677_12 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16677_13 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF1LA_1RD0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16677_14 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD---_1LE0RA_0LF1LA_1RD0LG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
