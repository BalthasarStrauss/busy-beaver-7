(* BSIM7_5688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107711601111951 ops=36034061 p=12 *)
Lemma bsim_5688_00 : halts (TM_from_str "1RB1LD_0RC0RF_1RD0LB_1RE0LD_1LA0RA_---0RG_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36034077). vm_cast_no_check (eq_refl (Some true)). Qed.
