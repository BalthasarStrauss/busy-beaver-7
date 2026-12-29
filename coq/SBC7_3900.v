(* SBC7_3900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_00 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RA_1LA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_01 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RA_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_02 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RA_1LA1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_03 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RC_1LA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3900_04 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RC_1LA0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_05 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3900_06 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA0RC_1LA0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LA1RA_1LA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_08 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LC0RA_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_09 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LC0RA_1LA1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_10 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LC0RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_11 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LF0RA_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3900_12 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE0RG_1LF0RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3900_13 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE1RA_1LA0RA_1LG0LF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3900_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0LF_1RE1RA_1LA0RA_1LG1LB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
