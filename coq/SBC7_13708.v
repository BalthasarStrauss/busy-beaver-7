(* SBC7_13708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13708_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE0LF_1RC1RF_0LG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13708_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LE1RB_0RB1RC_0RB0LF_0LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13708_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LE1RB_0RB1RC_0RB0LF_0LG1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13708_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF0RB_0RE0LF_1RC0RE_0LG0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13708_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LG1LD_1LE0RF_1LA0RA_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RG1RD_1RE0LF_1RA0LA_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13708_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LG1LD_1LE0RF_1LA0RA_0LC1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RG1RD_1RE0LF_1RA0LA_0RC1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13708_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RA1LC_0RF1LE_1RF1RC_0RG0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13708_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RA1LC_0RF1LE_1RF1RC_1RG0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13708_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE1LA_0LF0RC_1LE1LD_1RB0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE1RA_0RF0LC_1RE1RD_1LB0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13708_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE1LA_0LF0RC_1LE1LD_1RB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE1RA_0RF0LC_1RE1RD_1LB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13708_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RF0LD_0LE0RG_1LF0LE_1RD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LF0RD_0RE0LG_1RF0RE_1LD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13708_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RF0RA_0RE---_1LF1RG_0LG0RE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13708_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RG1LD_1LE0LF_1LA0RA_0RC---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1LG1RD_1RE0RF_1RA0LA_0LC---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13708_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LF_1RB1RE_0RB0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA1RF_1LB1LE_0LB0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13708_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LF_1RB1LA_0LG0RA_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RF_1LB1RA_0RG0LA_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
