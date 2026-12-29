(* BSIM7_12255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36650632266692 ops=21670181 p=12 *)
Lemma bsim_12255_00 : halts (TM_from_str "1RB---_0RC1RF_1RD0RG_1LE0RB_0LF0LE_1RA0LD_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21670197). vm_cast_no_check (eq_refl (Some true)). Qed.
