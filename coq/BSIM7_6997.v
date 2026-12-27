(* BSIM7_6997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47019139220059 ops=29471582 p=12 *)
Lemma bsim_6997_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_0RE1LE_1LF---_0LG0LE_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471598). vm_cast_no_check (eq_refl (Some true)). Qed.
