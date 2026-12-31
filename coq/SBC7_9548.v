(* SBC7_9548.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9548) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9548_00 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LE0LD_0LC---_1RB0RG_0LE1LE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RE0RD_0RC---_1LB0LG_0RE1RE_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_01 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1LB1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_02 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1RG0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_03 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1RG0LD_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1RG1RC_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_05 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1RG1RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1RG1RD_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_9548_07 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RC1LC_---0LC_1RG1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9548_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_1RC1LC_---0LC_0RG0RA_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9548_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_1RC1LC_---0LC_0RG0RA_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_9548_10 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_1RC1LC_---0LC_1RG0RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9548_11 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_1RC1LC_0RF0LC_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_9548_12 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_1RC1LC_0RF0LC_0RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9548_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LB_0LA0RE_1RC0LA_0RG---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9548_14 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LB_0LA0RE_1RC0LG_0RG---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
