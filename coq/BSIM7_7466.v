(* BSIM7_7466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368861634703 ops=22730682 p=10 *)
Lemma bsim_7466_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA0RE_0RF0LA_1LE0LD_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
