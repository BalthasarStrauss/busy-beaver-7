(* SBC7_16625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=1 *)
Lemma sbc7_16625_00 : ~halts (TM_from_str "1RB1RB_0RC0LE_1RD1RA_1LE1LF_0LB1LD_0LG0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1LD1LA_1RE1RF_0RB1RD_0RG0RA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [1] [1] [0;1;1] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=1 *)
Lemma sbc7_16625_01 : ~halts (TM_from_str "1RB1RB_0RC0LE_1RD1RA_1LE1LF_1RD1LD_0LG0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1LD1LA_1RE1RF_1LD1RD_0RG0RA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [1] [1] [0;1;1] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16625_02 : ~halts (TM_from_str "1RB1RB_0RC0LE_1RD1RF_1LB1RF_0LF1LC_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16625_03 : ~halts (TM_from_str "1RB1RB_0RC0LF_0LD0RG_1RE0LE_0RF0LE_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16625_04 : ~halts (TM_from_str "1RB1RB_0RC0LF_0LD0RG_1RE0LE_0RF1LC_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_16625_05 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LB1RD_1LE0RG_1LC0LF_0LD---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_16625_06 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LC1LD_0LE1LG_1RA0LF_1LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RC1RD_0RE1RG_1LA0RF_1RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16625_07 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1LA_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1RA_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16625_08 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1LA_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1RA_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16625_09 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1LF_0LE0LD_1RF1LC_0RA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1RF_0RE0RD_1LF1RC_0LA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16625_10 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RE_0LE---_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16625_11 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RE_0LE0RB_0RF0LB_0LA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16625_12 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16625_13 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16625_14 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
