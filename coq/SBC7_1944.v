(* SBC7_1944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1944_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RF_0LE0RB_1RB1LD_0RD1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1944_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RF_0LE0RB_1RB1LD_0RD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011101 d1a=0111 *)
Lemma sbc7_1944_02 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1LE_0LA0LC_1RE1RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1944_03 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD1RF_1LE1LG_0RG0LF_0LA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111100 d1=100100 d1a=1 *)
Lemma sbc7_1944_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_0RD1LC_1LE1RG_0LF0RA_0LA---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1944_05 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LC1LD_0LE1LF_0LF0RA_1RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RC1RD_0RE1RF_0RF0LA_1LA1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_06 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LD_0RE---_0RA1LF_0LG0LD_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_07 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LD_0RE---_0RA1LF_0LG0RA_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_08 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LD_0RE---_0RA1LF_0LG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_09 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LG_0LE0LG_0RA1LF_0LG1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_10 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LG_0LE0LG_0RA1LF_1LB1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_11 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LG_0LE0LG_0RA1LF_1RF1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_1944_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LG_0LE0RE_0RA1LF_0LG1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1944_13 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_0RA1LF_0RA0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1944_14 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_0RA1LF_0RA1LG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
