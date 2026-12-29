(* BSIM7_12145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98344260174 ops=28301273 p=12 *)
Lemma bsim_12145_00 : halts (TM_from_str "1RB0RC_1LC1RC_0RA0LD_1LE1RF_1LA0LE_0RD1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28301289). vm_cast_no_check (eq_refl (Some true)). Qed.
