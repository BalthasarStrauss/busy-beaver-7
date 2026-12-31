(* SBC7_14441.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14441) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_00 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LE_0RE0LA_1LF0RF_0LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_01 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LE_1RE0LG_1RF0RE_1LA0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14441_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RE_---1RE_1RF0RG_1LB1LC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LE_---1LE_1LF0LG_1RB1RC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14441_03 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD---_1LE0RG_0LF1RB_1RC1LD_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD---_1RE0LG_0RF1LB_1LC1RD_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14441_04 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RD_0LA0RE_1LA1LF_0LF1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LD_0RA0LE_1RA1RF_0RF1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14441_05 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1LA_0LB0LE_0LF0LF_1RA1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1RA_0RB0RE_0RF0RF_1LA1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B C [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14441_06 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14441_07 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RA_1RE0LF_1RF1RA_1LD1LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_08 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RF_1LE1LG_0LB1RD_0LD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14441_09 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RF_1LE1RG_0LB0LF_0LD0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14441_10 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RF_1LE1RG_0LB1LC_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_11 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LE_1LE1LF_0LB0RG_0RA---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_12 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_13 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE0RG_0LB---_0LD1LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14441_14 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE0RG_0LB---_0LD1LB_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.
