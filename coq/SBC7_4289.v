(* SBC7_4289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4289_00 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RF0RD_1LA---_1LF1RC_0LA0RG_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4289_01 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RF0RD_1LA---_1LF1RC_0LA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4289_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RF1RD_1LE0RC_1RF0LB_0LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4289_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RG1RD_1LE0RC_1RG1LF_0RA---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4289_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_0RC1LC_1LF1RD_1LC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA0RD_0LC1RC_1RF1LD_1RC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4289_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB---_1RF0LF_1LC0RG_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4289_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB---_1RF0LF_1LC0RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4289_07 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB---_1RF0LF_1LC0RG_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4289_08 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB0RE_1RF0LD_0RD0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4289_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB0RE_1RF1RB_0RD0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4289_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB0RE_1RF1RF_0RD0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4289_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LB1LG_1RF1RF_0RD0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4289_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0LD_1LC---_0RA0RF_1RE1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4289_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB---_1RF1RC_0LE1RB_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4289_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB---_1RF1RC_0LE1RB_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
