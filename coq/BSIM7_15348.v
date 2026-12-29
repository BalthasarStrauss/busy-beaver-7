(* BSIM7_15348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35197328429535 ops=26401367 p=12 *)
Lemma bsim_15348_00 : halts (TM_from_str "1RB1LE_1RC1RG_0RD1RA_1LE0RF_0LA0LE_0RD0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26401383). vm_cast_no_check (eq_refl (Some true)). Qed.
