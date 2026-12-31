(* SBC7_17081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17081_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE1LD_0LB0RD_---0RA_1RG0LD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE1RD_0RB0LD_---0LA_1LG0RD_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17081_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_0RE0RB_0LF---_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17081_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_0RE0RB_0LF---_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17081_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_0RA1LD_0RB0LF_0RC1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17081_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_0RA1RE_0RB0LF_0RC1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17081_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_0RE0RA_---0LF_0RG0LA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17081_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_1RE1RA_---1LB_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17081_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LC_1LE1LG_1RF1LB_---1RC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD0RC_1RE1RG_1LF1RB_---1LC_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17081_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_1LB0LG_1RF0LA_0RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_1RB0RG_1LF0RA_0LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17081_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0LE---_1RD1LC_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17081_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0LE0LB_0LC---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17081_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0RE0LB_0LC---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17081_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_1LE0LB_0LC---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17081_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_1LE0LB_0RD---_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17081_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_1LE0RC_1RA0LD_1LD---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
