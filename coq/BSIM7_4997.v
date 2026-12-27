(* BSIM7_4997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35191253369548 ops=23750971 p=12 *)
Lemma bsim_4997_00 : halts (TM_from_str "1RB1RF_0RC1RG_1RD0RC_1LE1RA_1RF0LE_0LF0LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23750987). vm_cast_no_check (eq_refl (Some true)). Qed.
