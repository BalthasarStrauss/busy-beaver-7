(* SBC7_17156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17156_00 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD---_1LE1RG_1LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17156_01 : ~halts (TM_from_str "1RB1RF_0RC0LB_0LD0LG_1LE0LC_1RD1LF_1LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_0RD0RG_1RE0RC_1LD1RF_1RB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17156_02 : ~halts (TM_from_str "1RB1RF_0RC0LB_0LD0RG_1LE0LA_1RC1LF_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_17156_03 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD---_1LE0LE_1RG0LF_0RA0RE_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17156_04 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17156_05 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17156_06 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17156_07 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17156_08 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RA_1LE0RA_1RC1RB_0RE1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17156_09 : ~halts (TM_from_str "1RB1RF_0RC0LB_1RD---_1LE0RE_0RF0LE_0LG0RC_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17156_10 : ~halts (TM_from_str "1RB1RF_0RC0LB_1RD1RB_0LE0RG_1LC0RF_1LD---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_17156_11 : ~halts (TM_from_str "1RB1RF_0RC0LC_0RD1RG_1LE1LA_1RA1RE_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17156_12 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LA1RD_0RE0LB_1LC0LF_0RB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RC_1RA1LD_0LE0RB_1RC0RF_0LB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17156_13 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1RE_0LE1LG_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17156_14 : ~halts (TM_from_str "1RB1RF_0RC0LC_1RD1LC_1RE1LB_1LB1RF_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
