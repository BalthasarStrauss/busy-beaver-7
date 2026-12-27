(* BSIM7_7964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37760816368359 ops=34977067 p=12 *)
Lemma bsim_7964_00 : halts (TM_from_str "1RB0LE_0LC0RC_1RE1LD_1LB0LG_0RF0RE_0LD1RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34977083). vm_cast_no_check (eq_refl (Some true)). Qed.
