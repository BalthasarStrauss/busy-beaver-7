(* BSIM7_4925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698407254083 ops=68814830 p=12 *)
Lemma bsim_4925_00 : halts (TM_from_str "1RB1LE_1LC0RD_---1LD_1RA1RE_1RF0LE_1RG0RC_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814846). vm_cast_no_check (eq_refl (Some true)). Qed.
