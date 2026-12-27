(* BSIM7_5181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63846587556075 ops=32085698 p=12 *)
Lemma bsim_5181_00 : halts (TM_from_str "1RB0LD_1RC1RA_1RD1RF_1LA0LE_1RD0RA_1LG0RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32085714). vm_cast_no_check (eq_refl (Some true)). Qed.
