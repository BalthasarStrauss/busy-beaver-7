(* SBC7_14429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14429_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1LA---_0LF1LA_1RB0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1RA---_0RF1RA_1LB0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14429_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1LA---_0LF1LA_1RB0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1RA---_0RF1RA_1LB0LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14429_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1LA---_0LF1LA_1RB0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1RA---_0RF1RA_1LB0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14429_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1LA---_0LF1LA_1RB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1RA---_0RF1RA_1LB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14429_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1LA---_1LF1LA_1RB1RA_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1RA---_1RF1RA_1LB1LA_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14429_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC0RA_0LE0RF_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC0LA_0RE0LF_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14429_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0LC0RG_0LE0RF_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0RC0LG_0RE0LF_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14429_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RB---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0LB---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_14429_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RC0RE_1LF0RF_1RA0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14429_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RB---_0LG1LF_0RA0LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LB---_0RG1RF_0LA0RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14429_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0RB---_0LG1LF_1RE0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0LB---_0RG1RF_1LE0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14429_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_1LA---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_1RA---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14429_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_1LE0RF_0RF1RE_1RC0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14429_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_0RB---_0LE1LF_0LA0RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RB_0LB---_0RE1RF_0RA0LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14429_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1LA1LE_0RF0LB_1RB0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1RA1RE_0LF0RB_1LB0LF_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
