(* SBC7_17029.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17029) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_17029_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RD_1LA0RG_1LF0LE_---1LA_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17029_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RF_0LA1RB_1LF0LB_0LB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17029_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD1RB_1LA1LB_---0LF_1LD0LF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17029_03 : ~halts (TM_from_str "1RB1RE_0RC1LA_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17029_04 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0LG_0LA1RB_0LF0LE_0RD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0RG_0RA1LB_0RF0RE_0LD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111010 d1a=1 *)
Lemma sbc7_17029_05 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RA_0LA1LC_1LB0RF_0RG0LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LA_0RA1RC_1RB0LF_0LG0RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17029_06 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA0LG_0LF0LE_1LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA0RG_0RF0RE_1RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17029_07 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA0LG_0LF0LE_1RD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA0RG_0RF0RE_1LD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17029_08 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1LA_0LA0RE_0LF0LG_---1LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1RA_0RA0LE_0RF0RG_---1RC_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17029_09 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RF_0LA0RB_0LF0LA_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17029_10 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RF_0LA0RB_1LA0LF_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17029_11 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RG_0LA0RB_1LA0LF_---1LD_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17029_12 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_0LA0RF_1LD0LD_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17029_13 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_0LA0RF_1LD0LD_0RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17029_14 : ~halts (TM_from_str "1RB1RE_0RC1LC_0LD1RA_1LB1LG_0RC0RF_1LC---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
