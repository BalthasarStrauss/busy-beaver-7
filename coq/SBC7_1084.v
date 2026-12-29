(* SBC7_1084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1084_00 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1LD_0LE0LC_1RF1RG_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1084_01 : ~halts (TM_from_str "1RB0LA_0LC---_1RE1LD_0LE1LD_1RC1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1084_02 : ~halts (TM_from_str "1RB0LA_0LC---_1RF0LD_0LE0RD_0RC1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LF0RD_0RE0LD_0LC1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1084_03 : ~halts (TM_from_str "1RB0LA_0LC---_1RG1LD_1LE0LC_1RE1RF_0RA0RG_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1084_04 : ~halts (TM_from_str "1RB0LA_0LC---_1RG1LD_1RE0LA_1RF0RE_1RB0RC_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_1084_05 : ~halts (TM_from_str "1RB0LA_0LC---_1RG1LD_1RE0LF_1LA0RF_1RE0RC_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LG1RD_1LE0RF_1RA0LF_1LE0LC_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1084_06 : ~halts (TM_from_str "1RB0LA_0LC---_1RG1RD_0LE0LG_0LF1LE_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_1084_07 : ~halts (TM_from_str "1RB0LA_0LC0LB_0LF0RD_0RE1RA_1LB0RC_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RB_0RF0LD_0LE1LA_1RB0LC_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1084_08 : ~halts (TM_from_str "1RB0LA_0LC0LC_0RE1LD_1RE1LA_---0RF_1RG0LA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1084_09 : ~halts (TM_from_str "1RB0LA_0LC0LC_0RE1LD_1RE1LA_---0RF_1RG1LA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1084_10 : ~halts (TM_from_str "1RB0LA_0LC0LC_0RE1LD_1RE1LA_---0RF_1RG1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1084_11 : ~halts (TM_from_str "1RB0LA_0LC0LC_1LE0RD_1RC0RA_1LG1LF_1LE---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RC_1RE0LD_1LC0LA_1RG1RF_1RE---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1084_12 : ~halts (TM_from_str "1RB0LA_0LC0LC_1RE1LD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1084_13 : ~halts (TM_from_str "1RB0LA_0LC0LC_1RE1LD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1084_14 : ~halts (TM_from_str "1RB0LA_0LC0LE_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
