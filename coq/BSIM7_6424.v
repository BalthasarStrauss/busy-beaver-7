(* BSIM7_6424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27030118998644 ops=25453543 p=10 *)
Lemma bsim_6424_00 : halts (TM_from_str "1RB0RA_1LC1LA_0RD1RC_0LE0LD_1LF1RG_1LG1LD_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25453559). vm_cast_no_check (eq_refl (Some true)). Qed.
