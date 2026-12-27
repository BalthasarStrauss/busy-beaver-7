(* BSIM7_9052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234245172200948 ops=41411847 p=12 *)
Lemma bsim_9052_00 : halts (TM_from_str "1RB1RE_1LC1RF_0RA1RD_0LD1LE_0LB0LE_1RG---_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411863). vm_cast_no_check (eq_refl (Some true)). Qed.
