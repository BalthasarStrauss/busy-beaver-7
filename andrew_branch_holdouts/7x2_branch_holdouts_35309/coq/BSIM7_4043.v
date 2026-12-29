(* BSIM7_4043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53631059435 ops=41844093 p=9 *)
Lemma bsim_4043_00 : halts (TM_from_str "1RB1LA_1LC0RE_---0LD_0LE0LG_1LF1RF_1RA1RF_0RB0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41844109). vm_cast_no_check (eq_refl (Some true)). Qed.
