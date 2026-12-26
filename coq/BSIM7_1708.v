(* BSIM7_1708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24230720721043 ops=25328481 p=12 *)
Lemma bsim_1708_00 : halts (TM_from_str "1RB1LE_1LC1RE_1RG1LD_0LE0LA_1RF1RC_0LG0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25328497). vm_cast_no_check (eq_refl (Some true)). Qed.
