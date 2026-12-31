(* SBC7_15061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_15061_00 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB0LG_0LD---_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_15061_01 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RB_1LE1RA_0LB1LG_0LD---_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15061_02 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LA_1LE1RA_0LB0LG_0LD0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15061_03 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1LA_1LE1RA_0LB0RC_0LD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15061_04 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1LA_0LE1LD_1RA0LC_0RG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1RA_0RE1RD_1LA0RC_0LG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15061_05 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1LA_0LE1LD_1RA0LC_0RG---_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1RA_0RE1RD_1LA0RC_0LG---_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15061_06 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1RE_0LE1RF_1LB0RC_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15061_07 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LC0LD_1RF1RE_0LB1RD_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15061_08 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RG_1RA0LE_0RC0LB_1RD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15061_09 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD---_0LE0RA_1RF1LE_1LC0LG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15061_10 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD0LE_0LC1LF_0LA1RF_1LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15061_11 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD1RB_1LE0RG_1RE0LF_0RD1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15061_12 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LB1LD_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15061_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LB1LD_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15061_14 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1RD_1RG0LA_1LG---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
