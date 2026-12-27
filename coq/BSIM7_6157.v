(* BSIM7_6157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192616765752 ops=30689729 p=10 *)
Lemma bsim_6157_00 : halts (TM_from_str "1RB1LC_0LA---_0LD1LC_0RE0LE_1RF0LC_1RG0RD_1RA0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30689745). vm_cast_no_check (eq_refl (Some true)). Qed.
