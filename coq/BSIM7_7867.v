(* BSIM7_7867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33530725848681 ops=32806471 p=12 *)
Lemma bsim_7867_00 : halts (TM_from_str "1RB1LF_1RC0RE_1LD0RG_0RA1RE_1RA0RC_0LA0LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32806487). vm_cast_no_check (eq_refl (Some true)). Qed.
