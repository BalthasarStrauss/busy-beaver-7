(* BSIM7_11367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228902172251960 ops=47045872 p=12 *)
Lemma bsim_11367_00 : halts (TM_from_str "1RB1LC_1RC---_0RD1RF_0LE1RG_1LA0RB_1RE0LF_1RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47045888). vm_cast_no_check (eq_refl (Some true)). Qed.
