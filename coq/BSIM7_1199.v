(* BSIM7_1199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745839933 ops=21075994 p=12 *)
Lemma bsim_1199_00 : halts (TM_from_str "1RB1LF_1LC1LC_1LG0LD_1RD0RE_1LA1RE_1LA0LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
