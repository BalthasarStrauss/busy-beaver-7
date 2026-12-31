(* SBC7_17319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17319_00 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LC_0RE1RE_0LB1RA_1LA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17319_01 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RF0LD_1LE1RG_0RE1LB_---1LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_1LF0RD_1RE1LG_0LE1RB_---1RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17319_02 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_0LE0RA_0LF1LB_1RF1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_0RE0LA_0RF1RB_1LF1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17319_03 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LA1LD_1LE---_1RF1LF_0LC1RB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0RA1RD_1RE---_1LF1RF_0RC1LB_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17319_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RB1LD_0RE0LC_---0RF_1RA0LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0LB1RD_0LE0RC_---0LF_1LA0RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17319_05 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LE1LD_0RE1LE_1LF0RF_1RA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RE1RD_0LE1RE_1RF0LF_1LA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17319_06 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF0LD_0LE0LB_1RC0LA_---1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17319_07 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF0RD_---1RE_1LF0RD_0LA1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF0LD_---1LE_1RF0LD_0RA1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17319_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF1LD_0RE1LC_---0RF_1RA0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF1RD_0LE1RC_---0LF_1LA0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17319_09 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD0LC_0RE1RA_0LB1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17319_10 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD0LC_0RE1RA_0LB1RF_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17319_11 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RD0LC_0RE1RA_0LG1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17319_12 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RF1LD_0LE0RB_0LC1LB_0RA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1LF1RD_0RE0LB_0RC1RB_0LA---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17319_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RD_1RE0LB_1RF---_0RA0LC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17319_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RD_1RE0LB_1RF---_1LA0LC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.
