(* BSIM7_9934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166270239302047 ops=43403382 p=12 *)
Lemma bsim_9934_00 : halts (TM_from_str "1RB1RE_1LC1RF_---1LD_1RA0LD_1RD0RF_1RG0RA_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43403398). vm_cast_no_check (eq_refl (Some true)). Qed.
