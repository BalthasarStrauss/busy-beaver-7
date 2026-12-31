(* SBC7_12618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12618_00 : ~halts (TM_from_str "1RB1LB_1LC0RC_0LE0RD_0RB1RD_0LA1LF_0LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LC_0RE0LD_0LB1LD_0RA1RF_0RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12618_01 : ~halts (TM_from_str "1RB1LB_1LC1LG_0LA1LD_1RE1LF_1LA0RD_1RE0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0RA1RD_1LE1RF_1RA0LD_1LE0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_12618_02 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LG0RD_0LE0RD_1LA---_1RC0LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RG0LD_0RE0LD_1RA---_1LC0RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12618_03 : ~halts (TM_from_str "1RB1LB_1RC---_1LC0LD_0LF1LE_1RF0LF_0LA0RG_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RC0RD_0RF1RE_1LF0RF_0RA0LG_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12618_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_1LG0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_1RG0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12618_05 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LG_1LG0LE_0LD0LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RG_1RG0RE_0RD0RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12618_06 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LC_0LF1LE_0LG0LC_0RA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RC_0RF1RE_0RG0RC_0LA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12618_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_0RB1RF_0RG0RE_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12618_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_1RB1RF_0RG0RE_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12618_09 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG0RF_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG0LF_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12618_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD1RE_0RG0LE_1LA0RD_1RE---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12618_11 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1RA1RE_0RC---_1LB0RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12618_12 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD0LF_1RA1RE_0RC---_1LG0RE_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12618_13 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_0LE0RF_0RF0LG_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_0RE0LF_0LF0RG_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12618_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0RF_0RE0LG_1LD1LF_0LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0LF_0LE0RG_1RD1RF_0RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
