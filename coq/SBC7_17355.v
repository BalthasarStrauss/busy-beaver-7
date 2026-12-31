(* SBC7_17355.v — 1 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17355_00 : ~halts (TM_from_str "1RB1RG_1RC1RG_0LD0RA_0RG1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
