(* BSIM7_6362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135635933105053 ops=37198208 p=7 *)
Lemma bsim_6362_00 : halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LC0LD_0RA0RF_0LE0RG_1RD1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
