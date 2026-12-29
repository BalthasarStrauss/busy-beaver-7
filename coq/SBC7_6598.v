(* SBC7_6598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6598_00 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD0RA_1RE0LC_0LE1LF_1RC0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6598_01 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1LA0LF_0RC1LD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6598_02 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1LA0LF_0RC1LD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6598_03 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1LA0LF_0RC1LD_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6598_04 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1LA0LF_0RC1LD_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6598_05 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1RB0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6598_06 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE0RA_1RB0LF_0RC1LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6598_07 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0RE0LD_1RF1LF_0LA0LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6598_08 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0RE1LF_1RF1LF_0LA0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6598_09 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RE_0LE1RA_1RF1LD_0RC1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6598_10 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RE_0RC1LF_1LD0RG_0LG---_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6598_11 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RF_0LE0LD_1LA1LB_0RD0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6598_12 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RF_0LE0LD_1LA1RF_0RD0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6598_13 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RF_0LE0LE_1LA1LB_0RD0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6598_14 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RF_0LE0LE_1LA1RF_0RD0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.
