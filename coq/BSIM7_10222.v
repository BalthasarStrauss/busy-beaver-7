(* BSIM7_10222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82033346835900 ops=43809781 p=12 *)
Lemma bsim_10222_00 : halts (TM_from_str "1RB1LE_1LC1RF_0RG0RD_---0LE_1LA0LE_1RC0RB_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43809797). vm_cast_no_check (eq_refl (Some true)). Qed.
