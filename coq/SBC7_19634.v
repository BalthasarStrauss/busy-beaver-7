(* SBC7_19634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_00 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LB_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RB_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_01 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LB_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RB_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_02 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LB_1LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RB_1RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_03 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_04 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RE_0LC0LF_1RC1LE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LE_0RC0RF_1LC1RE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19634_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RF_1LE1LA_1LA0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_0LD0LF_1RE1RA_1RA0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C D [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19634_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0LD_1LE0RE_1RG1LF_0LC0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0RD_1RE0LE_1LG1RF_0RC0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19634_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0LF_0LC0LE_1LC---_0RD0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0RF_0RC0RE_1RC---_0LD0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_0LF0RG_0RG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_0RF0LG_0LG---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19634_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_0LF0RG_1LB---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_0RF0LG_1RB---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19634_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RD_1LG0LE_0RF---_0RB0LD_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LD_1RG0RE_0LF---_0LB0RD_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19634_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RE_1LF0RE_---1RF_0RB0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LE_1RF0LE_---1LF_0LB0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19634_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RE_1LF1LA_---0RB_1LG0RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LE_1RF1RA_---0LB_1RG0LG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19634_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RE_1LF1LA_---0RB_1LG0RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LE_1RF1RA_---0LB_1RG0LG_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19634_14 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RB_1LE0LG_0LF0LE_0LA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LB_1RE0RG_0RF0RE_0RA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
