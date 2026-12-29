(* SBC7_6675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6675_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RF0LD_1LE1LF_0LC0LE_0RA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LF0RD_1RE1RF_0RC0RE_0LA1LF_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6675_01 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LD0LD_1RE0LB_1RF---_1RA0LA_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6675_02 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LD0LD_1RE0LB_1RF---_1RA0RE_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6675_03 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RF0LD_1RE0LB_1RF---_1RA0LA_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6675_04 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LA0RD_1RA1RE_0LF---_1RC1LA_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6675_05 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1RD_0RA0RE_0LF---_1RG0LG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6675_06 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1RD_0RE0RC_1RF0RA_---1LB_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6675_07 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RD0LB_1LB0RE_1RF1RC_---1LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6675_08 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RF0LD_1LE1LF_0LC0LE_0RA---_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1LF0RD_1RE1RF_0RC0RE_0LA---_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6675_09 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RF1LD_1RE0LD_1LC0RF_---1RA_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_6675_10 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RG0LD_1RE0LB_1RF---_0RG0RE_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6675_11 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RG0LD_1RE0LB_1RF---_1RA0LA_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6675_12 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RG0LD_1RE0LB_1RF---_1RA0RE_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6675_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_---1RD_0RB0RE_1LF1RD_0LG0LG_1RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6675_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_---1RD_0RB0RE_1LF1RD_0LG0RA_1RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
