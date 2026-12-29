(* BSIM7_13447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112056409066 ops=40275146 p=12 *)
Lemma bsim_13447_00 : halts (TM_from_str "1RB0LD_0LC1RA_1LA1LC_1LE0RB_1RF1RG_0LB0RE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40275162). vm_cast_no_check (eq_refl (Some true)). Qed.
