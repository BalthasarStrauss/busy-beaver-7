(* SBC7_2677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2677_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0LB_0RE1LF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2677_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0LB_0RE1RF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_2677_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0RG_1LE1RB_1RG0LF_1RG---_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2677_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RD_0RE1LF_1LF1RA_0LA0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2677_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RD_0RE1RF_1LF1RA_0LA---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2677_05 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RF_1RE0LD_1LE0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2677_06 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RG_1RE0LD_1LF0RB_0LB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2677_07 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RG_1RE0LD_1LF0RB_1RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2677_08 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RG_1RE0LF_1LF0RB_0LB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2677_09 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RG_1RE0LF_1LF0RB_1RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_2677_10 : ~halts (TM_from_str "1RB0LD_0RC1RA_0RD0RG_0LE0RB_1LF0LB_1LG---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_2677_11 : ~halts (TM_from_str "1RB0LD_0RC1RA_0RD1RG_0LE0RB_1LF0LB_1LG---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2677_12 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RF_1LE0RA_0LA1LE_1RG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_2677_13 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA0LE_1LC0LF_1RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2677_14 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
