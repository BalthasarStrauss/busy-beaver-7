(* SBC7_5748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5748_00 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB0RE_1RF0LE_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5748_01 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB0RE_1RF0LE_1RG---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5748_02 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB0RF_1RF---_1RG0LE_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_5748_03 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1LG_1RF0LE_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5748_04 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RE_0RF1RG_1LC---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5748_05 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RE_1RF0RG_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5748_06 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RE_1RF1RG_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5748_07 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RG_0RF0RA_1LA---_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5748_08 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RG_0RF0RA_1LA---_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5748_09 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RF0LD_1RA1RE_0RB1LG_1LA0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5748_10 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RE1LD_1LE0LG_1RF0LA_1LE0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LE1RD_1RE0RG_1LF0RA_1RE0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5748_11 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RG0LD_1LA---_0RF1LF_0LB1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LG0RD_1RA---_0LF1RF_0RB1RA_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5748_12 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LA0LD_0RE---_1RF1LB_1RG0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5748_13 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LA0RD_1LE---_1RF1LB_0LE0RG_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5748_14 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LE0RD_1RE---_0LF1RG_0RD1LB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
