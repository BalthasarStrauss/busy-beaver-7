(* BSIM7_1470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58816096559979 ops=23906466 p=12 *)
Lemma bsim_1470_00 : halts (TM_from_str "1RB---_0RC1RE_1LC1RD_1LE0LD_1RF0LD_1RG0RE_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23906482). vm_cast_no_check (eq_refl (Some true)). Qed.
