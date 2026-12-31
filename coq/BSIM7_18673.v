(* BSIM7_18673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42196191614910 ops=22455463 p=12 *)
Lemma bsim_18673_00 : halts (TM_from_str "1RB0LA_0LC0LD_---1LA_1LB1RE_0LF0RE_0RD1RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22455479). vm_cast_no_check (eq_refl (Some true)). Qed.
