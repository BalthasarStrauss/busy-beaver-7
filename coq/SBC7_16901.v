(* SBC7_16901.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16901) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16901_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RD_0RB0LE_1LA0LF_1RA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16901_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LE_1LC0RA_0RG0LF_0LB0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16901_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0LE_1LC0RA_1RF0LF_0LB0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16901_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1LE_0LE0RA_0LB1RF_1LC0LF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16901_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1LE_1LC0RA_0LB1RF_1LC0LF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16901_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1RA_0LE0RA_1RF1LE_---0LG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16901_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1RD_0RE0RB_1LF0LE_0LA1LF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16901_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1RD_1RE0RB_0LF0LF_0LA1LF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16901_08 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LA1RF_1LB1LE_0LD0RC_0RE0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16901_09 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD---_1RG1LE_0LD0RF_0RG0LB_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16901_10 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD0RE_1RF1LC_---0LB_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16901_11 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16901_12 : ~halts (TM_from_str "1RB1RD_1RC1LA_1RD0RG_1LE1RE_0RC0LF_1LB0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16901_13 : ~halts (TM_from_str "1RB1RD_1RC1LA_1RD1RG_1LE1RE_0RC0LF_1LB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16901_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA1LE_1LC0RB_1LF0RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_0RA1RE_1RC0LB_1RF0LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
