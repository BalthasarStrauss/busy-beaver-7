(* BSIM7_15976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35248488344635 ops=21831130 p=12 *)
Lemma bsim_15976_00 : halts (TM_from_str "1RB0RA_0RC0RG_1RD0LE_1LE0LD_1RF1LD_1RA1RF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21831146). vm_cast_no_check (eq_refl (Some true)). Qed.
