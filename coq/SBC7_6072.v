(* SBC7_6072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6072_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LF_0LE---_0LG0LF_1RG1LE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6072_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LF_0LE---_0LG0LF_1RG1LE_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6072_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1RE1RA_0LF0LD_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6072_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1RE1RA_0LF0RD_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_6072_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1RE1RA_0LF1RA_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6072_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1RE1RA_0LF1RB_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6072_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1LA_1RE0LF_1LD0RA_1LD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6072_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1LA_1RE0LF_1LD0RA_1LD0LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6072_08 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RD_0LE---_0LG0LF_1RG1LE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6072_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RD_0LE---_0LG0LF_1RG1LE_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6072_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_6072_11 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD1RF_1LE0LD_0LA1LD_0LG0RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6072_12 : ~halts (TM_from_str "1RB0RE_1RC1LA_0LD---_1LF1LA_1RF0LD_1RA0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6072_13 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RA_1RE0LF_1RF0RB_1LD0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6072_14 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RA_1RE0LF_1RF0RB_1LD1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
