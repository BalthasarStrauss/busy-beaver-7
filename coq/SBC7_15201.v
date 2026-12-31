(* SBC7_15201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15201_00 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RG1RB_0LE---_0LG0LF_1RG1LE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_15201_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RG1RD_1LA0RE_1LB0LF_1LE---_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G A [1] [0] [1;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_15201_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_---0LD_1RA0LF_1RA1RG_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_---0RD_1LA0RF_1LA1LG_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15201_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LC_1LA---_1RF0LA_0LE1LA_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RC_1RA---_1LF0RA_0RE1RA_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15201_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1LC_0RB1RF_0LG1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15201_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RF_0RF0RA_0LB0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15201_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE0LD_0RB1LF_1RD0LD_0RC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15201_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE0LD_0RB1LF_1RD0LD_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15201_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE0LD_0RE0RA_1RF0LF_0RB1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15201_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE0RD_0RF0LB_1RF1RG_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15201_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1LD_0RB1LF_1RD0LD_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15201_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1LD_0RB1RA_1RF0LF_0RB1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15201_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1LD_0RE0RA_1RF0LF_0RB1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15201_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LE1RD_---0RB_1RF1LA_1RA0RC_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [1] [0] [0;1] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15201_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_0LE0LC_1RC0LF_1RB0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
