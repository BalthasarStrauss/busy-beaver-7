(* BSIM7_10915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130689399964 ops=45994518 p=12 *)
Lemma bsim_10915_00 : halts (TM_from_str "1RB1LC_1LA0LF_0LD0LG_0RE1LA_1LB1RE_---0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45994534). vm_cast_no_check (eq_refl (Some true)). Qed.
