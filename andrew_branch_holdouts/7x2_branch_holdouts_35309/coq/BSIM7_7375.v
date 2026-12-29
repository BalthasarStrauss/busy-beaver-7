(* BSIM7_7375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=587642576455944 ops=294712500 p=8 *)
Lemma bsim_7375_00 : halts (TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LG_1LF0LD_1RB0LE_1LD1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 294712516). vm_cast_no_check (eq_refl (Some true)). Qed.
