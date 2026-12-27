(* BSIM7_4569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109885161020629 ops=26868711 p=12 *)
Lemma bsim_4569_00 : halts (TM_from_str "1RB1LE_1RC0LC_1RD0RA_1LE1RC_1RF0LE_1RG0LA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26868727). vm_cast_no_check (eq_refl (Some true)). Qed.
