(* BSIM7_2010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35032598001414 ops=28928385 p=12 *)
Lemma bsim_2010_00 : halts (TM_from_str "1RB0RE_1LC0LE_---1LD_0RB1LF_1RA1RE_1LG0LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28928401). vm_cast_no_check (eq_refl (Some true)). Qed.
