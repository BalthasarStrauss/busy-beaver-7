(* SBC7_18720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18720_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_0LB1RE_1RF1RA_0RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18720_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_1LC1RE_1RF1RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18720_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_1LC1RE_1RF1RA_0RC0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_18720_03 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RE0LD_0LB0RC_0RA1RC_1LG1LE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [1] [1] [0;0;1] [1] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18720_04 : ~halts (TM_from_str "1RB0LF_1LC1LC_1RD0LB_1LG1RE_1RF0LA_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18720_05 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LC_1RB1RE_---0RF_1LC1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RC_1LB1LE_---0LF_1RC1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18720_06 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0RD_1RA0LE_0RB1LC_---0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18720_07 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE0RD_0RB1LC_1RA0LD_---0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18720_08 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE0RD_0RB1RC_1RA0LD_---0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18720_09 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE0RD_1RB1LC_1RA0LD_---0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18720_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0LD_1LB0RG_0RA---_1LA0RE_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0RE0RD_1RB0LG_0LA---_1RA0LE_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18720_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_0LG0RB_1LF---_1RA1LD_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0LD_0RG0LB_1RF---_1LA1RD_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18720_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0LB1RE_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18720_13 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18720_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
