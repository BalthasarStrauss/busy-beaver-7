(* BSIM7_16259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979386 ops=21075994 p=12 *)
Lemma bsim_16259_00 : halts (TM_from_str "1RB0RC_0LA---_1LD1RC_0LE1LF_1RE0RC_1LD0LG_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
