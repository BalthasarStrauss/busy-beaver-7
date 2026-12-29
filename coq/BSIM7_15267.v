(* BSIM7_15267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32838778041301 ops=26330141 p=12 *)
Lemma bsim_15267_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_0RB1RD_1LA0LC_0LD1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26330157). vm_cast_no_check (eq_refl (Some true)). Qed.
