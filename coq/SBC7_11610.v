(* SBC7_11610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RF_1RE1RD_0LF---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RF_1RE1RE_0LF---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RF_1RE1RG_0LF---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RG_1RE0RB_0LF---_0LA1LF_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RG_1RE0RB_0LF---_0LA1LF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RG_1RE1LF_0LD---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11610_06 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RG_1RE1LF_0LD---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_11610_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LC1RD_0RE---_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_11610_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LC1RD_0RE---_1LF1RG_0LA0RB_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11610_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LF_1RF1LD_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11610_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LF_1RF1LD_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11610_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LG_1RF1LD_0RA0RF_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11610_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LG_1RF1LD_0RA0RF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11610_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LG_1RF1LD_1LF1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11610_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0RF_1RF1LD_0RA1LG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
