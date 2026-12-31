(* SBC7_17071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17071_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_0RC1LF_0RD---_1RB0LG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17071_01 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_0RC1LF_0RD---_1RF0LG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_17071_02 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_1RE0LF_0RF---_0RC0LD_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F C [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [1;1;0;0;1;1] [0;1;0;0;1;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17071_03 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RE0LD_1LB0RF_0RA0RD_1LE---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LE0RD_1RB0LF_0LA0LD_1RE---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17071_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RE0LD_1LB0RF_0RA0RD_1LE---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LE0RD_1RB0LF_0LA0LD_1RE---_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17071_05 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RE0LD_1LB0RF_0RA0RD_1RE---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LE0RD_1RB0LF_0LA0LD_1LE---_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17071_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1LA1LG_1LD0RF_1RA0LB_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17071_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LC_1RE1LB_0RF---_0LG0RA_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD0RC_1LE1RB_0LF---_0RG0LA_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17071_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD1LC_1RD1RE_0RG0RF_1RB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17071_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD1LC_1RD1RE_1RG0RF_1RB0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17071_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0RB---_0LB1LF_1LG0LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_0LB---_0RB1RF_1RG0RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17071_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE1LD_0RE---_0LB1LF_1LG0LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE1RD_0LE---_0RB1RF_1RG0RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17071_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0LG_0LB0LF_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0RG_0RB0RF_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17071_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LD_0LB1LF_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RD_0RB1RF_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17071_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1RC1LF_0LB0LD_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1LC1RF_0RB0RD_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
