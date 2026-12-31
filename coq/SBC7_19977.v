(* SBC7_19977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19977_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LC_1LA0LE_1RB0RF_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RC_1RA0RE_1LB0LF_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19977_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LC_1LA0LG_1RA1LF_0LE0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RC_1RA0RG_1LA1RF_0RE0LF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19977_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LC_1RB0LE_1LC1LF_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RC_1LB0RE_1RC1RF_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19977_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_1LF0LA_0RD1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_1RF0RA_0LD1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19977_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_1RF0LA_0LD0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_1LF0RA_0RD0LE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19977_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LF0LD_1LA---_1RE0RF_1RB0LG_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RF0RD_1RA---_1LE0LF_1LB0RG_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19977_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LG0LD_1LA---_1LE1LF_1RF0RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RG0RD_1RA---_1RE1RF_1LF0LA_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19977_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LG1RD_1RE0LE_0RC1RF_0LA---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19977_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RA1LD_1LA---_0RF1RB_0LA1LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1LA1RD_1RA---_0LF1LB_0RA1RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19977_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RA1LD_1LA---_0RF1RB_1LB1LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1LA1RD_1RA---_0LF1LB_1RB1RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19977_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19977_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19977_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LC_1RE1RB_0RA0RA_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19977_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LC_1RE1RB_0RA0RA_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19977_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE0RD_1RA1RC_1LF0LE_1RG1LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE0LD_1LA1LC_1RF0RE_1LG1RC_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
