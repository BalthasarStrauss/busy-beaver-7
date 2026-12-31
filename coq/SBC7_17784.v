(* SBC7_17784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17784_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1LA0LG_1LD1LC_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_1RA1LD_1RA0RG_1RD1RC_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17784_01 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE0LD_0RC1LF_1LD1RD_0LD1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LE0RD_0LC1RF_1RD1LD_0RD1RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17784_02 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LA0RD_1RE0LG_1LF1RB_---1LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LB_1RA0LD_1LE0RG_1RF1LB_---1RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_17784_03 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD0LD_1LA1LG_1RF0RA_1LC1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LE_1RD0RD_1RA1RG_1LF0LA_1RC1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17784_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE0RD_1RE1LG_0RB1LF_0RD0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1RE0LD_1LE1RG_0LB1RF_0LD0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17784_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_1LE1LD_1LF0RD_0LA1LF_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_1RE1RD_1RF0LD_0RA1RF_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17784_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0LG_1LF1LG_0LA0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0RG_1RF1RG_0RA0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17784_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0LG_1LF1LG_0LA0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0RG_1RF1RG_0RA0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17784_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RC_1LA1RC_1LC1LF_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LC_1RA1LC_1RC1RF_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17784_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA0RG_0LA1RC_1LB1LF_0RG---_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RA0LG_0RA1LC_1RB1RF_0LG---_1LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17784_10 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0RA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0LA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17784_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1LG_1LE0LF_0RA1LC_0LE1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1RG_1RE0RF_0LA1RC_0RE1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17784_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD0RF_1LA0LD_1RA1LC_0LE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD0LF_1RA0RD_1LA1RC_0RE0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17784_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD0RF_1LA0LG_1RA1LC_0LE0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD0LF_1RA0RG_1LA1RC_0RE0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17784_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_1LA0LG_1RF1LC_1RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_1RA0RG_1LF1RC_1LB1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.
