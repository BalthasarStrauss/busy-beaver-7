(* BSIM7_17698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63422593718 ops=20549639 p=12 *)
Lemma bsim_17698_00 : halts (TM_from_str "1RB0LG_1LC1RC_1LF1RD_---0RE_1LA1RE_0RF1LG_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20549655). vm_cast_no_check (eq_refl (Some true)). Qed.
