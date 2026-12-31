(* SBC7_20161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20161_00 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1RD_0RE0LG_1RC0RF_1RC---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20161_01 : ~halts (TM_from_str "1RB1RD_0RC1RG_0LD1RE_1LE0LG_1RF0LB_---1RA_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20161_02 : ~halts (TM_from_str "1RB1RD_0RC1RG_0LD1RE_1LE0LG_1RF0LB_---1RA_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20161_03 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LC0RA_1LE0LA_1RF0LD_---0RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20161_04 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD---_0RE0RG_1RB0LF_1LE1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20161_05 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RA_0LE0RC_0RA1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20161_06 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RA_0LE0RC_0RF1LE_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20161_07 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RA_0LE0RC_1RE1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20161_08 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RA_1LA0LE_---0LF_1LD0LB_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20161_09 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1RA_0LE1RC_1RF0LF_1LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_20161_10 : ~halts (TM_from_str "1RB1RD_1LB0LC_1LD1LC_0LE0RF_1RE1RA_0RA1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20161_11 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD0LF_0RE0RG_0LA1RC_0RE0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20161_12 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LE_0RE0LC_0LF0RG_1RC0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20161_13 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LE_0RE0LC_0LF0RG_1RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20161_14 : ~halts (TM_from_str "1RB1RD_1LC---_---1LD_0LE0RG_1LF0LD_1LG0LA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_---1RD_0RE0LG_1RF0RD_1RG0RA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
