(* BSIM7_2581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929945662833 ops=17839218 p=12 *)
Lemma bsim_2581_00 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE1LG_1LF1LD_0LA0RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17839234). vm_cast_no_check (eq_refl (Some true)). Qed.
