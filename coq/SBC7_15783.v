(* SBC7_15783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_15783_00 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RD0LB_---0RE_1RA1RF_1RB0RC_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15783_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_0LF0RB_---1LD_1LA0LG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_0RF0LB_---1RD_1RA0RG_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15783_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15783_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RF1LD_1LE0LA_1LF0RF_1LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0LF1RD_1RE0RA_1RF0LF_1RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15783_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LF0LD_0RE1RG_0LC1LA_1RD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RF0RD_0LE1LG_0RC1RA_1LD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15783_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LG0RD_0LG0LE_0RF0LC_0RB---_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RG0LD_0RG0RE_0LF0RC_0LB---_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01111 d1=11111 d1a=1 *)
Lemma sbc7_15783_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RG1LA_---1LE_0RB1LF_0LG0LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LG1RA_---1RE_0LB1RF_0RG0RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A D [1] [1] [1;1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15783_07 : ~halts (TM_from_str "1RB1LD_1LC1RC_0LA1RD_0LF0RE_0LF1RB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0RA1LD_0RF0LE_0RF1LB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15783_08 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0LB_1LE---_1LA0LF_0LG0RA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0RB_1RE---_1RA0RF_0RG0LA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15783_09 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0RA_0LE0LF_1LA0RA_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0LA_0RE0RF_1RA0LA_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15783_10 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RE0RA_0LC0LG_0LF1LD_1LA0LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LE0LA_0RC0RG_0RF1RD_1RA0RF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15783_11 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LB0RA_0LE0LF_1LA0RA_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_1RB0LA_0RE0RF_1RA0LA_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15783_12 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LB0RA_0LE0LF_1LA0RA_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_1RB0LA_0RE0RF_1RA0LA_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15783_13 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE1RA_1RD0LB_0LF0LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15783_14 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE1RA_1RF0LB_0LF0LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
