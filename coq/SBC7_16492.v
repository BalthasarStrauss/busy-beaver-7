(* SBC7_16492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_00 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LE1RD_0RE0LF_0LF0RG_1RG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_01 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RB1RD_0RE0LF_1LF0RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LB1LD_0LE0RF_1RF0LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_02 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RB1RD_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LB1LD_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_03 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_04 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_05 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RD1LA_0RF0LE_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LD1RA_0LF0RE_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_06 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_07 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_08 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_09 : ~halts (TM_from_str "1RB1LG_0LC1LE_0LA1RD_0RE0LC_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_0RA1LD_0LE0RC_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16492_10 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RF1LD_1LA0RE_0LC0RB_0RD0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1LF1RD_1RA0LE_0RC0LB_0LD0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16492_11 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RF1LD_1LA0RE_0LC0RB_0RD0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1LF1RD_1RA0LE_0RC0LB_0LD0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16492_12 : ~halts (TM_from_str "1RB1LG_0LC1LF_0LE0RD_1LC0LB_1RA1LG_---1RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_0RE0LD_1RC0RB_1LA1RG_---1LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_16492_13 : ~halts (TM_from_str "1RB1LG_0LC1LF_0RD1RC_1LE0RE_1RB0LB_0LB0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_0LD1LC_1RE0LE_1LB0RB_0RB0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16492_14 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LE1RD_0RC0LF_0RB---_0LA0RA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_1RE1LD_0LC0RF_0LB---_0RA0LA_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
