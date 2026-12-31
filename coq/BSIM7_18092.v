(* BSIM7_18092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17627096422809 ops=20939748 p=12 *)
Lemma bsim_18092_00 : halts (TM_from_str "1RB---_0RC0RG_1LD0RA_1LE1RG_0LF0LD_1RA0RA_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20939764). vm_cast_no_check (eq_refl (Some true)). Qed.
