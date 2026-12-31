(* BSIM7_17889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6603745757666 ops=19330500 p=8 *)
Lemma bsim_17889_00 : halts (TM_from_str "1RB---_0RC0LD_1RD0RE_1LE0RA_1RG0LF_1LE1RD_1RC0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 19330516). vm_cast_no_check (eq_refl (Some true)). Qed.
