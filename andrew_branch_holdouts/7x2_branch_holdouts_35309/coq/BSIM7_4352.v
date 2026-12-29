(* BSIM7_4352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83746913258 ops=48019554 p=12 *)
Lemma bsim_4352_00 : halts (TM_from_str "1RB1RG_1LC1RE_---0LD_1LE1RB_0RF0LG_0RB1RG_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
