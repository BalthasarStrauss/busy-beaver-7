(* BSIM7_7071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464766946701 ops=38055400 p=12 *)
Lemma bsim_7071_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LE1LD_0LC---_1LF0LC_0LG1LC_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38055416). vm_cast_no_check (eq_refl (Some true)). Qed.
