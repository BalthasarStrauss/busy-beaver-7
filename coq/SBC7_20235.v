(* SBC7_20235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20235_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_1RG1RD_1LF1LE_0LB0RC_1LA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20235_01 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LF1LD_0RA0LG_0RB1RC_1RE1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RF1RD_0LA0RG_0LB1LC_1LE1RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20235_02 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1LD_0RA---_0RB0LF_---0LC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1RD_0LA---_0LB0RF_---0RC_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20235_03 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1LD_0RA---_0RB0LF_0LG0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1RD_0LA---_0LB0RF_0RG0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20235_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1LD_0RA---_0RB0LF_0RB0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1RD_0LA---_0LB0RF_0LB0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20235_05 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1LD_0RA0LF_0RB0LD_0LG---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1RD_0LA0RF_0LB0RD_0RG---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20235_06 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1RD_0LA0LE_0RB0LF_0LG---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1LD_0RA0RE_0LB0RF_0RG---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20235_07 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LF_1RB---_0LG1RG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20235_08 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1LF_1RF---_0RC1RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20235_09 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1LF_1RF---_0RC1RG_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20235_10 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1RB_1RA0RF_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20235_11 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1RB_1RA0RF_0RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20235_12 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1RD_1RA0RF_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20235_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC1RD_1RA0RF_0RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20235_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LA1RB_1RC1LG_1LF---_1LD0LF_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_0RA1LB_1LC1RG_1RF---_1RD0RF_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
