(* SBC7_11977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11977_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE0LD_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11977_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD0RA_1LE0LD_1RC1LD_---0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11977_02 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LA_0RE0RB_1RF1LC_0LE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11977_03 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LG_1RE---_1LF1RF_0RB0LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11977_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0RE_0RE1RD_1LF0RA_0LG---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11977_05 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_0RG0LC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_06 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_07 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_08 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_09 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_10 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_11 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11977_12 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LG_1RE---_1LF1RF_0RB0LC_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11977_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LB1LA_1RE0LC_1LA1RG_---1LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11977_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LB1LA_1RE0LC_1LD1RG_---1LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
