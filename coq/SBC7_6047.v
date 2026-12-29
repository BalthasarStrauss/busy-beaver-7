(* SBC7_6047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6047_00 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD0LF_1LE0RG_0RD0LB_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6047_01 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD0LF_1LE0RG_0RD0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6047_02 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD0LF_1LE0RG_0RD0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6047_03 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1LG_1RE---_0RF1RA_1LA1RF_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_6047_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_0LD1LE_1RF0LG_1RA0RF_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_6047_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_0LD1LE_1RF0LG_1RA0RF_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6047_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_0LE1LD_1RF0RG_1RG1RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6047_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RA1LE_1RF0LG_0RD0RF_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6047_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LC_1LF0LD_1RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6047_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LC_1LF0RC_1RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6047_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LC_1LF1RC_1RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_6047_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LE_1RF0LB_0RG0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_6047_12 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LE_1RF0LG_1RA0RF_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_6047_13 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RE1LE_1RF0LG_1RA0RF_1LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6047_14 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB---_1RF1LE_0LD0RF_0RG1LA_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
