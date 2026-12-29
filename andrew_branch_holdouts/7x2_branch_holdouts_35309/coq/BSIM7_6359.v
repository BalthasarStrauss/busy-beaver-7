(* BSIM7_6359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26126027171 ops=115857575 p=2 *)
Lemma bsim_6359_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD0RA_1LE0LF_1LA0LD_1LG---_0RG1RA") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115857591). vm_cast_no_check (eq_refl (Some true)). Qed.
