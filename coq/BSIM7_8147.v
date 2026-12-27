(* BSIM7_8147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132078980564131 ops=36633566 p=12 *)
Lemma bsim_8147_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD1RB_1LE0LE_1RF0LD_1RA0RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36633582). vm_cast_no_check (eq_refl (Some true)). Qed.
