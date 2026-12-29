(* BSIM7_11913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25433502096963 ops=34619036 p=12 *)
Lemma bsim_11913_00 : halts (TM_from_str "1RB0LD_0RC1RF_0LD---_1LE1RE_1LA0RA_0RD1RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34619052). vm_cast_no_check (eq_refl (Some true)). Qed.
