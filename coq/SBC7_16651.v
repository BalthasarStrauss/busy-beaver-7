(* SBC7_16651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16651_00 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1LC_0LE0LE_0RG1LF_1RG1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16651_01 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1RF_0LE0RA_0RG1LC_1LF0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16651_02 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD---_1RG0LE_0LD1RF_1LD0RA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16651_03 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0LD_0LE1LD_1RE1RB_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16651_04 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0RE_1RC1LD_0LF1LC_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16651_05 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0RE_1RC1LD_1LF1LC_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16651_06 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0RG_0LE1LD_1RE1RB_1RA0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16651_07 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0RG_0LE1LD_1RF1RB_1RA0RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16651_08 : ~halts (TM_from_str "1RB1RB_1RC0RF_0RD0LB_1LE1RA_1LF0RG_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16651_09 : ~halts (TM_from_str "1RB1RB_1RC0RF_0RD0RD_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16651_10 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LA_0LF1LE_0LG0LD_0RA---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RA_0RF1RE_0RG0RD_0LA---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16651_11 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LA_0LF1LE_0LG0LD_0RA---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RA_0RF1RE_0RG0RD_0LA---_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16651_12 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LA_1LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RA_1RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16651_13 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LA_1LF1LE_0LG0LD_0RA---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RA_1RF1RE_0RG0RD_0LA---_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16651_14 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LG_1LF1LE_0LC0LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RG_1RF1RE_0RC0RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
