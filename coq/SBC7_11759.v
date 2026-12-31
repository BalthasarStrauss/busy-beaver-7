(* SBC7_11759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_11759_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RF1LD_1RA1LB_---0RF_0LG0RA_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_11759_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RF1LD_1RA1LB_1RD0RF_0LE0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11759_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_1RA0LC_0LF---_0LD0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11759_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LB_0RE1RB_0LG0LF_1RD---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11759_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LB_1RE0LF_0LG1RF_---0RE_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11759_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LB_1RE1RB_0LG1RF_---0RE_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11759_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LD_0RD0LE_0LF---_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD1RD_0LD0RE_0RF---_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_11759_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_0LA1RA_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_11759_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_0LA1RA_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11759_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_0LB1RA_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11759_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_0LB1RA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11759_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_0LB1RA_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_11759_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_0LF1RA_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11759_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_1LB1RA_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_11759_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB0RD_1RF---_1LB1RA_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.
