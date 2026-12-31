(* SBC7_11494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11494_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD1RD_1RC0LE_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=- *)
Lemma sbc7_11494_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_0RA1LF_0RG0RA_1RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7B mir=False T0=80000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RD0RF_1RG1RE_0LA---") c0.
Proof. solve_sbc7b_vm 80000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11494_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11494_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11494_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_1RA0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_1RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11494_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LD_0RF0RA_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11494_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA1LF_0RG0RA_1RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
