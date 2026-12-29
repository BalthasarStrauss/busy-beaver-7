(* BSIM7_15537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=303183825368390 ops=26746805 p=12 *)
Lemma bsim_15537_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LD0LB_1RE0RA_1LA0RA_1LB1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26746821). vm_cast_no_check (eq_refl (Some true)). Qed.
