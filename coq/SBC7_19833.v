(* SBC7_19833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19833_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RF0LA_0RE0LC_0LG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19833_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RG0LA_0RE0LF_1LD1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RE_0LB1LA_0RD0LG_0LD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LE_0RB1RA_0LD0RG_0RD1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RG_0LB1LA_0RD---_0LD1LB_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LG_0RB1RA_0LD---_0RD1RB_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_04 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RG_0LB1LA_1RB---_0LD1LB_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LG_0RB1RA_1LB---_0RD1RB_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19833_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RE_1RF1LA_0RF0RG_0LC0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19833_06 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1RG_1RF1LA_0RF---_0LC0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19833_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0LF_1RE1RG_0LA1LB_---0RG_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0RF_1LE1LG_0RA1RB_---0LG_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1] [0] [0;1;1;0] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_08 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_1LE0RB_0LA0LB_1RF0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_1LE0RB_1RB0LB_1RF0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RC_1LE0RB_0LG0LB_1RF0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RC_1LE0RB_0LG0LB_1RF0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_12 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RC_1LE0RB_1LG0LB_1RF0LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RC_1LE0RB_1LG0LB_1RF0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19833_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RG_1LE0RB_0LA0LB_1RF0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
