(* SBC7_12281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12281_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LC_0LE1RB_0LF1LE_1RC1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12281_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_0RE1RE_0LF1RG_1LC1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12281_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_0RF---_1RA1LF_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12281_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1LF---_1RA1LF_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12281_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1LF1LE_1RA1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_12281_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1LF1LE_1RA1RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_12281_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1LF1LE_1RA1RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12281_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1LF1RC_1RA1LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12281_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1RF---_1RA1LF_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=011 d1a=011 *)
Lemma sbc7_12281_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1RF0RB_1LC1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_12281_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1RF1LE_---1RG_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12281_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1RF1RB_1LC1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12281_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LD1LE_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=0101 *)
Lemma sbc7_12281_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE---_0LF1LB_1RF1RD_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12281_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE0LC_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
