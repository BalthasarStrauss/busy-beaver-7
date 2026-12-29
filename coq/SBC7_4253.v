(* SBC7_4253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4253_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LG_0LE0RB_1LA---_1LD0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4253_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1LC1RE_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4253_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1RE0LC_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4253_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1RE0LF_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4253_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1RE0LF_1LA0RA_0LD0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4253_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1RE1RE_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4253_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RA_1RE1RF_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4253_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE0RA_0LA1RB_0RA0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4253_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE0RA_0LA1RB_1LC0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_4253_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC0LD_0LA1LE_1LF0LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_4253_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC0LD_1RB1LE_1LF0LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4253_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LC1LD_1LA0LE_0RF0RA_1LE1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RC1RD_1RA0RE_0LF0LA_1RE1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_4253_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0LE_1LF0LE_0LA1LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_4253_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0LE_1LF0LE_1RB1LD_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4253_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.
