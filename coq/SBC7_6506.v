(* SBC7_6506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6506_00 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LE1RD_1RE1RA_1RC0LF_0LD1LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6506_01 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LG1LD_1RE0LF_1RA1RD_1LD0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6506_02 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LG1LD_1RE0LF_1RA1RD_1RB0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6506_03 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RA1LD_1RE0LE_1LA0RF_0RC---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6506_04 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RD1LC_1RE0LB_1RF---_1RA0RA_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6506_05 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_0LB1LD_1RC1RF_0RA0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6506_06 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_0LB1LD_1RC1RF_0RA0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6506_07 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_0LB1LD_1RE1RF_0RA0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6506_08 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_0LB1LD_1RE1RF_0RA0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6506_09 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_0LB1RA_1RF0LF_0RD1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6506_10 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6506_11 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6506_12 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RE1LD_1LB1RF_1RF1RF_1RA0RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6506_13 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RF1LD_1RD0LE_0LB1LC_1RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_6506_14 : ~halts (TM_from_str "1RB0RG_0LC0LC_1RG1LD_0LE0LB_1RF1RA_1LB0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.
