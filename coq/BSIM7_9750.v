(* BSIM7_9750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147448151113775 ops=42789801 p=12 *)
Lemma bsim_9750_00 : halts (TM_from_str "1RB1LE_1LC0LD_---1LD_1RA0RF_0LB0LF_1RG0LA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42789817). vm_cast_no_check (eq_refl (Some true)). Qed.
