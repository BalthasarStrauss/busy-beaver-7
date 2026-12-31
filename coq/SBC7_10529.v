(* SBC7_10529.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10529) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10529_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_0LG1RE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10529_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1LG0RA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10529_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1LG0RA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10529_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1LG1RE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_10529_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1RF1LG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_10529_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1RF1LG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10529_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LG_0LG0RA_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_10529_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LG_0LG1LE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_10529_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LG_1RF1LE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_10529_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0RG_0RG1LE_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10529_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF0LB_0LA0RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10529_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF0LB_0LA0RA_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10529_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF0LB_0LA0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10529_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF1LG_0LA0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10529_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF1RA_0LA0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
