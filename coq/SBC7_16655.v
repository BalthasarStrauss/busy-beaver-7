(* SBC7_16655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16655_00 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1LG1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16655_01 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD1RC_0LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LE_1RD1LC_0RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16655_02 : ~halts (TM_from_str "1RB1RB_1RC1RF_0LD1RE_1RA0LC_1LD1LE_0RD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16655_03 : ~halts (TM_from_str "1RB1RB_1RC1RF_0LD1RE_1RA0LC_1LE1LD_0RD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16655_04 : ~halts (TM_from_str "1RB1RB_1RC1RF_0RD0LD_1LE1RG_0LB0RC_1LE---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16655_05 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RE_1RA0LC_1LD0RB_0RG0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16655_06 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RE_1RA0LC_1LD0RB_0RG0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16655_07 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RE_1RA0LC_1LD0RB_1RG0LE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_16655_08 : ~halts (TM_from_str "1RB1RB_1RC1RF_1RD0LE_1LC0RF_1LD0LE_0RG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G F [1] [0] [0] [0] [1;1;1;0] [0;1;1;0] [0;0;1;1] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16655_09 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1LA_1RA1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16655_10 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1RE_1RF0LC_1LD---_1RA0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16655_11 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD1RG_1RA1LE_---0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16655_12 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16655_13 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1RE_1RA0LC_1LF0RB_---0LC_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16655_14 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1RE_1RA0LC_1LF0RB_---0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
