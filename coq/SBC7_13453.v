(* SBC7_13453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13453_00 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD0RF_1LE0LD_1RC0LG_0RA---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD0LF_1RE0RD_1LC0RG_0LA---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_01 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD1LG_0RE0LB_1RF0LA_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD1RG_0LE0RB_1LF0RA_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_02 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD1RF_0RE0LB_0RF---_1LG0RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD1LF_0LE0RB_0LF---_1RG0LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_03 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD0LC_0LE0RG_1LF0RB_1RD0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_04 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_05 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_0LE---_0RF0LG_1LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_06 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_0LE0RA_0RF1RC_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13453_07 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD1RE_1LA0LF_0LE0RF_0RG---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD1LE_1RA0RF_0RE0LF_0LG---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_08 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LE_1RB0RG_1LF0LE_1RB0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13453_09 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LE_1RB0RF_0RE0LF_0LG---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=101 *)
Lemma sbc7_13453_10 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1RC_1RA0RE_1LF0LE_1LA0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D A [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;0;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_13453_11 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1RE_1RB0RA_0LF0RG_1LC1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13453_12 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1RG_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13453_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_13453_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LA_0RE0LG_0RF---_1RG0LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RA_0LE0RG_0LF---_1LG0RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C A [0] [0] [1] [0] [1;0;0;1;0] [0;0;0;1;0] [1;1;0;0;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.
