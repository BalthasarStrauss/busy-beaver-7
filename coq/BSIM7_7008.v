(* BSIM7_7008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310905806647 ops=30718258 p=12 *)
Lemma bsim_7008_00 : halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1LA0LD_0RF0RG_1RB1LG_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718274). vm_cast_no_check (eq_refl (Some true)). Qed.
