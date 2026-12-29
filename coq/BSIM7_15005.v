(* BSIM7_15005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36130212147 ops=26164534 p=12 *)
Lemma bsim_15005_00 : halts (TM_from_str "1RB0LE_1LC1RA_0LD1LC_0RE1LA_1RF1LA_0RG1LD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164550). vm_cast_no_check (eq_refl (Some true)). Qed.
