(* SBC7_19992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19992_00 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19992_01 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0LE_1LC0RF_0LA1RD_1LA0RE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19992_02 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD---_1RE0LE_1LA0RF_0RB1LA_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19992_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD---_1RE0LE_1LA0RF_0RB1LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19992_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD0RA_1RC1RE_1LF---_0RD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19992_05 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD0RA_1RC1RE_1LF---_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19992_06 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19992_07 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_0RE0LE_1RF0RB_0LA0RG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19992_08 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RD_0RA1LE_1LF1RB_1LA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD0LD_0LA1RE_1RF1LB_1RA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19992_09 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RD_0RD1LE_1LF1RB_1LA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD0LD_0LD1RE_1RF1LB_1RA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_19992_10 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1LA_1RF1LB_---1RF_0RB1LC_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD1RA_1LF1RB_---1LF_0LB1RC_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19992_11 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0LF_0LE1RA_1LF0RG_1LC0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD0RF_0RE1LA_1RF0LG_1RC0RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19992_12 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD1RF_1LA0LC_0RF---_1RD1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD1LF_1RA0RC_0LF---_1LD1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19992_13 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LC1LD_1LA1LD_0RE0LF_0RA---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1RC1RD_1RA1RD_0LE0RF_0LA---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19992_14 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LC_1RB0LC_1RF---_0RD0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
