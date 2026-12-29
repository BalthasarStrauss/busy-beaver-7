(* BSIM7_14150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16717745035474 ops=22671043 p=12 *)
Lemma bsim_14150_00 : halts (TM_from_str "1RB1RF_0RC1RE_1RD1RF_1LE0LE_1RA0LD_1RA0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22671059). vm_cast_no_check (eq_refl (Some true)). Qed.
