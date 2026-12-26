(* BSIM7_1669.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17983213238 ops=24315194 p=6 *)
Lemma bsim_1669_00 : halts (TM_from_str "1RB0RB_0RC0RG_0RD1RG_1RE---_1LF0LG_1RA1LG_0LE0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24315210). vm_cast_no_check (eq_refl (Some true)). Qed.
