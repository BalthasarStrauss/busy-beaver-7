(* BSIM7_6374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70205477813964 ops=20383127 p=7 *)
Lemma bsim_6374_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_1RG0LC_0RF0RA_0RB---_0LG0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.
