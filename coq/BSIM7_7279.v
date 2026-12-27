(* BSIM7_7279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54709032010314 ops=29131865 p=9 *)
Lemma bsim_7279_00 : halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA1LE_0RF0LE_0LG0LD_1RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29131881). vm_cast_no_check (eq_refl (Some true)). Qed.
