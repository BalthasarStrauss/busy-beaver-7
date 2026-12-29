(* BSIM7_12581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10510447092507 ops=40641161 p=8 *)
Lemma bsim_12581_00 : halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_1LE0LG_0LF0LD_1LA0LC_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40641177). vm_cast_no_check (eq_refl (Some true)). Qed.
