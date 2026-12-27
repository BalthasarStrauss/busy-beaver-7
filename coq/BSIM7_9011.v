(* BSIM7_9011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163212663750 ops=41349613 p=12 *)
Lemma bsim_9011_00 : halts (TM_from_str "1RB1RF_1LC1RA_---0LD_1LA1LE_0LG0RA_1RD1LC_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41349629). vm_cast_no_check (eq_refl (Some true)). Qed.
