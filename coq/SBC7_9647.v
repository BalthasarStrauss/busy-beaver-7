(* SBC7_9647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9647_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RD_0RF0LE_1RF0LE_0LA0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9647_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RG_0RF0LA_0LC1RD_1LD1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9647_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RG_0RF0LA_0LC1RD_1LG1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9647_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RG_0RF0LA_0LC1RD_1RA0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9647_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RG_0RF0LA_0LC1RD_1RA0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9647_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RG_0RF0LA_0LC1RD_1RA1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9647_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RG_0RF1LE_0LC1RF_1RA0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9647_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1LF_---0LA_0LA1RD_0LA0RB_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9647_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LD_1LE0RB_0LA0LF_0RA1LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9647_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LD_1LE0RB_0LA0LF_0RA1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_9647_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_---0LF_1LE0LG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9647_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LB0LF_0LB0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9647_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LB0LF_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9647_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LB0LF_1RD0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9647_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA1RA_0LB0LF_1RD0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.
