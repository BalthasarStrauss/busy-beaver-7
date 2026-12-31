(* SBC7_15393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1RC---_0LG0LE_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0RG0RE_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1RC---_0LG0LE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0RG0RE_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0RF_1RC---_0LG0LE_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0LF_1LC---_0RG0RE_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0RF_1RC---_0LG0LE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0LF_1LC---_0RG0RE_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE1RF_1RC---_0LG0LE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE1LF_1LC---_0RG0RE_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15393_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LG_0LE0LC_0RF1RE_1RC---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RG_0RE0RC_0LF1LE_1LC---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15393_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0RD_0LE1RG_1RF0LB_0RC---_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0LD_0RE1LG_1LF0RB_0LC---_0LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15393_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_0RE1RF_1LB0RA_1LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RE_0LE1LF_1RB0LA_1RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15393_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE---_1LF0RA_1LG0RC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE---_1RF0LA_1RG0LC_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [1;1;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15393_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE---_1LF0RA_1LG1LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE---_1RF0LA_1RG1RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [1;1;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15393_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15393_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
