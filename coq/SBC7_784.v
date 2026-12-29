(* SBC7_784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_784_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB0RE_0LF1RA_1LD0RA_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_784_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB1LC_1RF1LE_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_784_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB1LG_1RB1RF_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_784_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB1LG_1RB1RF_1RA0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_784_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RE1RF_1LF0RA_0RF0LB_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_784_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RE1RF_1LF0RA_0RF0LB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_784_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RE1RF_1LF0RA_1RF0LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_784_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RE1RF_1LF0RA_1RG1LC_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_784_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LC_1RA1RF_1RC1LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RB0RC_1LA1LF_1LC1RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_784_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LB0LF_1RB1RF_0RE0LG_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_784_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LB_0LF1RE_1RA0RA_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_784_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LB_0RB1LF_1RB0RE_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_784_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LB_1LB0RF_1RB0LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_784_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LD_0LF1RE_1RA0RA_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_784_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LC0LD_0RB1LF_1RB0RE_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
