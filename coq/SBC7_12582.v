(* SBC7_12582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12582_00 : ~halts (TM_from_str "1RB---_0LB0LC_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12582_01 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RE_0LE---_0RF0LG_1LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12582_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LA1RD_0RE1LB_1LF0RC_0LG0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0RA1LD_0LE1RB_1RF0LC_0RG0RD_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12582_03 : ~halts (TM_from_str "1RB---_0LC0LE_1RD1LC_0RE0LB_1RF0RG_1RA0LF_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12582_04 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1RE1RD_0RF0LD_1LF1LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1LE1LD_0LF0RD_1RF1RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12582_05 : ~halts (TM_from_str "1RB---_0LC0LG_0LF1RD_0RE0LB_1LC1LA_1RD1LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF1LD_0LE0RB_1RC1RA_1LD1RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12582_06 : ~halts (TM_from_str "1RB---_0LC0RA_0RF0RD_0LE1RB_1RC0LG_1LD1RE_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12582_07 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0LE0RG_0RF0LC_0RG0LD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RF1RA_0RE0LG_0LF0RC_0LG0RD_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12582_08 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE0RA_1LC0LD_1RG1RF_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12582_09 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_1RE1LA_0LE0RF_1LB1RC_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12582_10 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_1LC1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0110 d1a=- *)
Lemma sbc7_12582_11 : ~halts (TM_from_str "1RB---_0LC1LD_1LF0RD_1RE0LC_1LF0RG_1LD0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RF0LD_1LE0RC_1RF0LG_1RD0RF_0LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12582_12 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_1RF0RG_0LG0LC_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12582_13 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RD1RE_0RF0RG_1RA0LG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12582_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB1LA_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB1RA_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
