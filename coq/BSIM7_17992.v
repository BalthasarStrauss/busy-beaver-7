(* BSIM7_17992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30123755425229 ops=22286581 p=12 *)
Lemma bsim_17992_00 : halts (TM_from_str "1RB0RF_0RC1RG_1RD0RD_1LE0LD_1RA1LD_0RE0LA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22286597). vm_cast_no_check (eq_refl (Some true)). Qed.
