(* BSIM7_10799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228902172251981 ops=45332079 p=12 *)
Lemma bsim_10799_00 : halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_1LE---_0LF1LB_0RC1LG_1LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45332095). vm_cast_no_check (eq_refl (Some true)). Qed.
