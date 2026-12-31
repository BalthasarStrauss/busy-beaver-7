(* SBC7_17049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17049_00 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_1LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17049_01 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_1LD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17049_02 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_1LD1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_17049_03 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RD_0RA---_1LA0LF_1LC1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17049_04 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RF_0LA0RE_1LD0LC_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17049_05 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RG_0LA0RB_0LF---_0RC0LF_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17049_06 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RG_0LA0RF_0LF---_0RC0LF_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17049_07 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD0RA_1LA0LG_0LB1RF_1LD---_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17049_08 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RA_0LA1LA_0LF---_1RC0LG_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17049_09 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17049_10 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17049_11 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_17049_12 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RA_0RD1LE_1LA0LF_---1LG_1RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17049_13 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17049_14 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_0LA---_1LC0LC_0LG0LE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_0RA---_1RC0RC_0RG0RE_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
