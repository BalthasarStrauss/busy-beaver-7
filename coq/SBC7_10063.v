(* SBC7_10063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_00 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_0RA1LD_0LB0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_01 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_0RA1LD_0LB0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_02 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_0RA1LF_0LB0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_03 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_0RA1LF_0LB0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_04 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_0RA1RF_0LB0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_1RA0LA_0LB0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_06 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_1RA1RF_0LB0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10063_07 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_1RA1RF_0LB0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_10063_08 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RC_1LE1RE_1RD1RB_---1LG_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10063_09 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RA_1RE0LG_0LA0RE_1LE1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LA_1LE0RG_0RA0LE_1RE1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10063_10 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LE0RA_0LA0LB_0RG0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_10063_11 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LE0RA_0RE0LB_0RG0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10063_12 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10063_13 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10063_14 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD1LC_1LE1RG_1RD1LA_---0LA_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
