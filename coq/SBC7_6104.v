(* SBC7_6104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6104_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_0LE0LG_1LC1RG_1RE0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6104_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RB0LD_1RE1LD_1RF1LC_1RC1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6104_02 : ~halts (TM_from_str "1RB0RF_0LC---_1RB1LD_1LE0LA_0RF0LA_1RG1RF_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6104_03 : ~halts (TM_from_str "1RB0RF_0LC---_1RB1LD_1LE0LA_0RF1RC_1RG1RF_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6104_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RC1RD_0LE1RF_0LC1LE_0RG0LA_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6104_05 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0LB_1LE1LC_1LD1LF_1RG0LA_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LD0RB_1RE1RC_1RD1RF_1LG0RA_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6104_06 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6104_07 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0LD_0RE1RB_1LB1RF_1RG0RD_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6104_08 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0LD_0RE1RB_1LF1RG_0LC0RD_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6104_09 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6104_10 : ~halts (TM_from_str "1RB0RF_0LC---_1RD0LD_1LE0RG_1LF1LD_1RD0LA_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LD0RD_1RE0LG_1RF1RD_1LD0RA_0LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6104_11 : ~halts (TM_from_str "1RB0RF_0LC---_1RD1LC_1RF1LE_0RA0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6104_12 : ~halts (TM_from_str "1RB0RF_0LC---_1RD1LC_1RF1LE_0RA0LC_1RE1RG_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6104_13 : ~halts (TM_from_str "1RB0RF_0LC---_1RD1LC_1RF1LE_1LF0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6104_14 : ~halts (TM_from_str "1RB0RF_0LC---_1RE0LD_0RE1RG_1LF0RD_1LC0LE_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
