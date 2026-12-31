(* SBC7_8236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8236_00 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RB0RD_0LE1LF_1RC0LF_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0LB0LD_0RE1RF_1LC0RF_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_8236_01 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RE0LA_1RB1LF_1RA1RG_---0LD_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8236_02 : ~halts (TM_from_str "1RB1LD_1LC---_0LA1RD_0LF0RE_1LC1RE_0LG0LC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0RA1LD_0RF0LE_1RC1LE_0RG0RC_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8236_03 : ~halts (TM_from_str "1RB1LD_1LC---_0LB1RA_1RE1LD_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8236_04 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1LC_1RE1RF_1RD0LC_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_8236_05 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1RC_1LE0LA_1RF1RE_0RG0LE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_8236_06 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1RC_1LE0LA_1RF1RE_0RG0LG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_8236_07 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1RC_1LE0LA_1RF1RE_0RG1RF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_8236_08 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1RC_1LE0LA_1RF1RE_0RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8236_09 : ~halts (TM_from_str "1RB1LD_1LC---_0LE1LD_1RA0LC_1RE1RF_0RG0RA_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8236_10 : ~halts (TM_from_str "1RB1LD_1LC---_0LE1LD_1RA0LC_1RE1RF_0RG1RA_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_8236_11 : ~halts (TM_from_str "1RB1LD_1LC---_0RA0RD_1LE0LB_1RF0LA_1RG0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_8236_12 : ~halts (TM_from_str "1RB1LD_1LC---_0RA0RD_1LF0LE_1LD0RG_0RG0LE_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8236_13 : ~halts (TM_from_str "1RB1LD_1LC---_0RD1RA_0LF0RE_0RG1LD_1RE0LA_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8236_14 : ~halts (TM_from_str "1RB1LD_1LC---_0RD1RA_0LF0RE_0RG1LD_1RE0LA_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
