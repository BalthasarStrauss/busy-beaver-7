(* SBC7_15362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15362_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_0RE1LA_0LF0RG_1LA---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_0LE1RA_0RF0LG_1RA---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_15362_01 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_1RE0LE_1LF---_1LC0LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_1LE0RE_1RF---_1RC0RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_15362_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RE0LD_0LE---_1LC0LF_1RF0RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_15362_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RE0LD_0LE---_1LC0LF_1RF0RA_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15362_04 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RE1RD_1LF0RE_0RB0LD_1RB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15362_05 : ~halts (TM_from_str "1RB1LB_1LC1LD_---0RB_0LE0RD_1RA1LF_0LG0LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_---0LB_0RE0LD_1LA1RF_0RG0RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15362_06 : ~halts (TM_from_str "1RB1LB_1LC1LD_---0RB_0LE0RD_1RA1LF_0LG1LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_---0LB_0RE0LD_1LA1RF_0RG1RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15362_07 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LD0LB_1LE0RC_0RF---_1LA0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RD0RB_1RE0LC_0LF---_1RA0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15362_08 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_0LG0RE_0RB0LG_0LA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_0RG0LE_0LB0RG_0RA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15362_09 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_0RG0RE_0RB1LD_0LA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_0LG0LE_0LB1RD_0RA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15362_10 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_0RG0RE_0RB1LE_0LA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_0LG0LE_0LB1RE_0RA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15362_11 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_1LA0RE_0RB1RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_1RA0LE_0LB1LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B G [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15362_12 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_1LG0RE_0RB1RB_0LA0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_1RG0LE_0LB1LB_0RA0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15362_13 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0LA1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0RA1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15362_14 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0LA1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0RA1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
