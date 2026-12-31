(* BSIM7_18851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32990910247758 ops=25164812 p=12 *)
Lemma bsim_18851_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA---_1RE0LD_1LF1LF_1RG1LA_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25164828). vm_cast_no_check (eq_refl (Some true)). Qed.
