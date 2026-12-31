(* SBC7_13077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13077_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0LF1LG_1RB1LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0RF1RG_1LB1RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13077_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_0LB1RB_1LD1LF_0LB0LA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_0RB1LB_1RD1RF_0RB0RA_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13077_02 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE0LB_1RB1LF_0LG0LE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE0RB_1LB1RF_0RG0RE_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13077_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_0LE0LB_1RF1LC_0LG0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_0RE0RB_1LF1RC_0RG0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13077_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13077_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE1RD_0LF0LF_1RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13077_06 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13077_07 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LE0LB_1LB0LE_0LD0LA_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0RE0RB_1RB0RE_0RD0RA_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13077_08 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LE0LB_1LB0RF_0LD0LA_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0RE0RB_1RB0LF_0RD0RA_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13077_09 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LF_0LE1RD_1LB1LC_0RA0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0RF_0RE1LD_1RB1RC_0LA0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13077_10 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LB_0RF1LC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RB_0LF1RC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13077_11 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13077_12 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RE_0LE0RF_1RA1LF_0LD0LB_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13077_13 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RG_0LE0LB_1LF0RF_0RC1LF_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13077_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1RG0LG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1LG0RG_0RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
