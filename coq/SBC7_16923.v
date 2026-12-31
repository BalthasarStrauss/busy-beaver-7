(* SBC7_16923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_00 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_01 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RF_0RF0LB_1LB1RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LF_0LF0RB_1RB1LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_02 : ~halts (TM_from_str "1RB1RE_0LC---_1RG1LD_0LE0RF_0RF0LB_1LB1RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LG1RD_0RE0LF_0LF0RB_1RB1LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_03 : ~halts (TM_from_str "1RB1RE_0LC0LA_0RD0RB_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_04 : ~halts (TM_from_str "1RB1RE_0LC0LA_0RG0RD_1LA---_0RF0LE_1LD1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_05 : ~halts (TM_from_str "1RB1RE_0LC0LA_0RG0RD_1LA---_0RF0LE_1LG1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_06 : ~halts (TM_from_str "1RB1RE_0LC0LA_0RG1RD_0LA---_0RF0LE_1LG1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_07 : ~halts (TM_from_str "1RB1RE_0LC0LA_0RG1RD_0LE---_0RF0LE_1LB1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16923_08 : ~halts (TM_from_str "1RB1RE_0LC0LA_1LD1LB_0RE0RB_0RG1RF_1RG---_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16923_09 : ~halts (TM_from_str "1RB1RE_0LC0LB_0LE1RD_1RC1LG_0RA0LF_---1LG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_0RE1LD_1LC1RG_0LA0RF_---1RG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16923_10 : ~halts (TM_from_str "1RB1RE_0LC0LB_0LE1RD_1RC1RD_0RA0LF_---1LG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_0RE1LD_1LC1LD_0LA0RF_---1RG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_11 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA---_0RF0LE_1RG0RD_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16923_12 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LC_1RG0LE_0RG0RF_0LB0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16923_13 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RF1LD_0RE1RB_0RG1LB_0RA---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16923_14 : ~halts (TM_from_str "1RB1RE_0LC0LC_1LD1RC_1RA0LB_1RF---_1RG0LG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
