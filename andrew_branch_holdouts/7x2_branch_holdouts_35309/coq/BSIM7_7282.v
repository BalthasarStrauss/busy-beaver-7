(* BSIM7_7282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19352977493 ops=264749682 p=12 *)
Lemma bsim_7282_00 : halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LB0LE_1RF0LA_1RF1RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264749698). vm_cast_no_check (eq_refl (Some true)). Qed.
