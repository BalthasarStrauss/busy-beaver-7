(* BSIM7_3889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57947491916063 ops=20017893 p=12 *)
Lemma bsim_3889_00 : halts (TM_from_str "1RB---_1LC0LB_1RE1RD_0LD1LB_1RF0RC_0RG0RB_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20017909). vm_cast_no_check (eq_refl (Some true)). Qed.
