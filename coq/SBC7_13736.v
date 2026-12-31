(* SBC7_13736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13736_00 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LA1LD_0LE0RE_1RF0RB_0LG0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RA1RD_0RE0LE_1LF0LB_0RG0RF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13736_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LA1LD_0LE0RE_1RF0RB_1LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RA1RD_0RE0LE_1LF0LB_1RG0RF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13736_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RB1LD_0LE0RE_1RF0RB_1LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1LB1RD_0RE0LE_1LF0LB_1RG0RF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13736_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RF1LA_0LE1LE_0LF0LD_0LG0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1LF1RA_0RE1RE_0RF0RD_0RG0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_13736_04 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RD1RA_0LG1LE_0LF0LA_1LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0LD1LA_0RG1RE_0RF0RA_1RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A E [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13736_05 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE1RA_0LC1LC_0RG1LF_---0LD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13736_06 : ~halts (TM_from_str "1RB0LD_1LC1RD_---0LD_0RE1LE_0LF0RG_1RA1LA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13736_07 : ~halts (TM_from_str "1RB0LD_1LC1RD_---0LD_0RE1LE_0LF0RG_1RG1LA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13736_08 : ~halts (TM_from_str "1RB0LD_1LC1RD_---1LA_0RA1LE_0LG1LF_0LA0LG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LD_---1RA_0LA1RE_0RG1RF_0RA0RG_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13736_09 : ~halts (TM_from_str "1RB0LD_1LC1RD_---1LA_0RA1LE_0LG1LF_0LA0RD_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LD_---1RA_0LA1RE_0RG1RF_0RA0LD_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13736_10 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13736_11 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_0RE1RE_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13736_12 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RF0RE_0LB---_0RB0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13736_13 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RE0LD_1RE0RG_1RF0LF_1LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13736_14 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LF1RD_0RE0LB_1RC0RE_---0LG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
