(* SBC7_19534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_00 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF0LD_1LE0LG_1LB0LG_---0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF0RD_1RE0RG_1RB0RG_---0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_01 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF0LD_1LE1LA_1LB0LG_---0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF0RD_1RE1RA_1RB0RG_---0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19534_02 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RF1LD_0LE0RG_1LB0LE_---1RD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RF_1LF1RD_0RE0LG_1RB0RE_---1LD_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=001 *)
Lemma sbc7_19534_03 : ~halts (TM_from_str "1RB1LC_1LC1LG_0LD0LC_1RE1LB_0RF1RA_1RE0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RG_0RD0RC_1LE1RB_0LF1LA_1LE0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C B [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19534_04 : ~halts (TM_from_str "1RB1LC_1LC1LG_1LE0RD_---1RC_1LF1RE_1RA1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RG_1RE0LD_---1LC_1RF1LE_1LA1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19534_05 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RE1LD_0RA0LB_1LF0RC_---1LB_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1RG_1LE1RD_0LA0RB_1RF0LC_---1RB_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19534_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RF0LD_1LE---_0LB0RF_0RA0RG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19534_07 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA1LA_1RF1RE_0RD1RG_0RB0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19534_08 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA1LA_1RF1RE_0RD1RG_1LE0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_09 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_10 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LD0LD_0RE0LA_1LF0RG_1RF0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_11 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19534_12 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1RD_0RB0RC_1LD1LF_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LD_0RE1LD_0LB0LC_1RD1RF_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_13 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF0LD_0RE0LA_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19534_14 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF0LD_0RE1RC_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
