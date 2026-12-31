(* SBC7_11495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=- *)
Lemma sbc7_11495_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_0RA1LF_0RG0RA_1RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA1LD_0RF0RA_0LG0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=- *)
Lemma sbc7_11495_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_0RA1LF_0RF0RA_1RA0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11495_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1LE1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1LE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11495_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
