(* BSIM7_3237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74304278377755 ops=27769835 p=12 *)
Lemma bsim_3237_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0RD_0LE0RE_0LG0RF_1LD0LD_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27769851). vm_cast_no_check (eq_refl (Some true)). Qed.
