(* BSIM7_13079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102696568409 ops=34924334 p=8 *)
Lemma bsim_13079_00 : halts (TM_from_str "1RB---_1LC1RB_0LA1RD_1LB0LE_1RF0RE_1LG0LC_1LD0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34924350). vm_cast_no_check (eq_refl (Some true)). Qed.
