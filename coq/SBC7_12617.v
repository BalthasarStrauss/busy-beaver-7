(* SBC7_12617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12617_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE1LF_0RA0LD_0LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE1RF_0LA0RD_0RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12617_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE0LG_0LC0LD_0LB---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE0RG_0RC0RD_0RB---_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12617_02 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RD_0RF1LE_1RF1RA_1RG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12617_03 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RF_1RE0RB_0LA---_0RD1LG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12617_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB0RF_0LA1RE_1LG0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12617_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_1LG0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12617_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD---_0RC0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12617_07 : ~halts (TM_from_str "1RB1LB_0LC---_1LD1RD_1RE0LE_0LF1LG_0LA0RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RD1LD_1LE0RE_0RF1RG_0RA0LG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [1] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12617_08 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA0LC_1RE0RG_0RF1RG_1RB0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LD_1RA0RC_1LE0LG_0LF1LG_1LB0RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12617_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1LE_1LG1RB_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1RE_1RG1LB_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12617_10 : ~halts (TM_from_str "1RB1LB_0LC1LD_0LG0RD_1LE1RF_0RD---_1LF0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RD_0RG0LD_1RE1LF_0LD---_1RF0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12617_11 : ~halts (TM_from_str "1RB1LB_0LC1LD_1LG0LD_0RE0RC_0RF0RG_1RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12617_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0LF_0LE0RE_1RF1LC_0RA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0RF_0RE0LE_1LF1RC_0LA1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12617_13 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_12617_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE---_1LG1LA_0RC0LC_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
