(* SBC7_2494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LB_1LF1RC_0LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_2494_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LB_1LF1RC_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LB_1LF1RC_0LA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LB_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LB_1LF1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_2494_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LD_1LF1RC_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE0LD_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1LF_1LF1RC_0LA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_08 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1LF_1LF1RC_0LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2494_09 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1LF_1LF1RC_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1LF_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1LF_1LF1RG_0LA---_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1LF_1LF1RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1RF_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2494_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RF1RD_0RE1RF_1LF1RG_0LA---_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
