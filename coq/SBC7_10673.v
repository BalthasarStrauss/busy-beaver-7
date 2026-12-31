(* SBC7_10673.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10673) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10673_00 : ~halts (TM_from_str "1RB1RB_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD1RA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10673_01 : ~halts (TM_from_str "1RB1RB_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10673_02 : ~halts (TM_from_str "1RB1RB_1LC---_1LD0LC_1RE0RG_0LA0RF_1RD1RA_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10673_03 : ~halts (TM_from_str "1RB1RB_1LC---_1LD0LC_1RE1LD_1RG1RF_0RA0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10673_04 : ~halts (TM_from_str "1RB1RB_1LC---_1LD0LC_1RE1LD_1RG1RF_0RA0RE_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10673_05 : ~halts (TM_from_str "1RB1RB_1LC---_1LE0RD_0RG0LB_1RF0RD_0RC0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10673_06 : ~halts (TM_from_str "1RB1RB_1LC---_1RA0LD_1LE1RG_1RF0LA_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10673_07 : ~halts (TM_from_str "1RB1RB_1LC---_1RA1RD_0RF0LE_1RG1LF_0LE0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10673_08 : ~halts (TM_from_str "1RB1RB_1LC---_1RB0LD_1LE1RG_1RF0LA_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10673_09 : ~halts (TM_from_str "1RB1RB_1LC---_1RB0LD_1RE0LA_1LF1RG_1RE1LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10673_10 : ~halts (TM_from_str "1RB1RB_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10673_11 : ~halts (TM_from_str "1RB1RB_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LD_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10673_12 : ~halts (TM_from_str "1RB1RB_1LC---_1RE0RD_0RC0LE_1LF0RA_1RC0LG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10673_13 : ~halts (TM_from_str "1RB1RB_1LC---_1RG0LD_1RE1LF_0RE1RA_1RC0LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10673_14 : ~halts (TM_from_str "1RB1RB_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
