(* BSIM7_11065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24718637943263 ops=27420950 p=12 *)
Lemma bsim_11065_00 : halts (TM_from_str "1RB0RF_1LC0RG_1RD0RC_1LE0LD_1RA1LB_0LG---_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27420966). vm_cast_no_check (eq_refl (Some true)). Qed.
