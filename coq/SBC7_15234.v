(* SBC7_15234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15234_00 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0LG_0LF1LE_0LC0LD_0RA---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD0RG_0RF1RE_0RC0RD_0LA---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15234_01 : ~halts (TM_from_str "1RB0RG_1RC1LA_0LD---_1LF0LE_1RG1LD_1RF1RA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15234_02 : ~halts (TM_from_str "1RB0RG_1RC1LA_1RD0LD_1RE0LF_1LF0LA_---0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15234_03 : ~halts (TM_from_str "1RB0RG_1RC1LA_1RD1RE_0RE0LD_1LF1RA_0LC1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15234_04 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RB_0LA1LE_1LF1LA_0LC0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD0LB_0RA1RE_1RF1RA_0RC0RE_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15234_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15234_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD0RF_1LC0LE_1LB0LA_1RE---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15234_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD1LF_0LE1RC_0RF0LG_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD1RF_0RE1LC_0LF0RG_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15234_08 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD1LF_1LE1RC_0LB0LG_---0RA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD1RF_1RE1LC_0RB0RG_---0LA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_15234_09 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1LA1RE_0RF0LE_0LC---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15234_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RD_1LF0RE_---0LC_1RG0RB_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15234_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RF_0LA1RE_0LC0LE_0RA1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15234_12 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RD_1LF0RE_---0LC_1RG0RB_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15234_13 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD0LA_---0LE_1RF0LF_1RC1LA_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15234_14 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD0RA_0LE0RE_1LB0RF_0LD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_1RD0LA_0RE0LE_1RB0LF_0RD0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
