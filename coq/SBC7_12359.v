(* SBC7_12359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12359_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LE1RB_1LD0LC_1RF1LC_0RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12359_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LG0RG_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12359_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LG0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12359_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1RD0LG_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12359_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0RB_1RE0LB_0RB0RA_1LA0LB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12359_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0RB_1RE0LB_0RB0RA_1LA0LB_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12359_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF0RB_1RE1RC_0RB0RA_1LA0LB_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12359_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF1LD_1LE0RA_1LF1LC_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RF1RD_1RE0LA_1RF1RC_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12359_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF1RD_1LF0RE_1RC0RG_0LA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12359_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF1RD_1LF0RE_1RC1RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12359_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA1LG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12359_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1LE0RC_1LF---_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12359_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RC0LD_1LE0RG_1LF---_1RA1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12359_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RD0LD_1LE1RF_1LA0RC_0RE0RA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12359_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE0LD_1LB0RA_1RD1LF_1LE---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
