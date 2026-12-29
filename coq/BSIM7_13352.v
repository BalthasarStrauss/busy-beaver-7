(* BSIM7_13352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63358595645879 ops=25849146 p=12 *)
Lemma bsim_13352_00 : halts (TM_from_str "1RB---_1LC1RE_1RE1LD_0LC1RG_0RF0RA_0LA0RG_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25849162). vm_cast_no_check (eq_refl (Some true)). Qed.
