(* SBC7_14741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_14741_00 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1RE_0LA0RG_1LF1RB_1RE0LC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14741_01 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1RF_0LE1RA_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_02 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LB_0LE1RB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_03 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LC_0LE1RB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_04 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LD_0LE1RB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_05 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_0LE1RB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14741_06 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RG_0LE1RB_1RA0LF_1LE1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_07 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD1RD_0LE0LG_1RA0LF_1LE1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_08 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD1RD_0LE1RB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14741_09 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD1RG_0LE1RB_1RA0LF_1LE1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14741_10 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RG_0LE---_1LF0LC_0LA0RE_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14741_11 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RG_0LE---_1LF0LC_0LA0RG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14741_12 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RG_0LE---_1LF0LC_0LA0RG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14741_13 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_0LF0RD_1RG0LB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14741_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_0RG0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
