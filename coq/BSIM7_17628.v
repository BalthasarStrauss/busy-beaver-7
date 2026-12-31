(* BSIM7_17628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2588072977620 ops=20898400 p=12 *)
Lemma bsim_17628_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD1RA_1LA1RG_1LF0LD_1LC0LD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20898416). vm_cast_no_check (eq_refl (Some true)). Qed.
