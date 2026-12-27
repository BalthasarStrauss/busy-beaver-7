(* BSIM7_10044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270858413282503 ops=43740792 p=12 *)
Lemma bsim_10044_00 : halts (TM_from_str "1RB0RG_0RC0RB_1RD1LA_0LE1LC_1RG1LF_1LE0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
