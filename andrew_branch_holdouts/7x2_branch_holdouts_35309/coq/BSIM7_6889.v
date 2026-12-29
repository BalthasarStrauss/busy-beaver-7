(* BSIM7_6889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178095721956 ops=228239502 p=4 *)
Lemma bsim_6889_00 : halts (TM_from_str "1RB0RD_1LC---_1RA1LC_1RF1LE_0LD0LG_0RA0RF_1LB1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 228239518). vm_cast_no_check (eq_refl (Some true)). Qed.
