(* BSIM7_13886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81521328144 ops=21972184 p=12 *)
Lemma bsim_13886_00 : halts (TM_from_str "1RB0RC_1LC0LD_0RA0LD_1LE1RF_1LA0LE_1RG---_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21972200). vm_cast_no_check (eq_refl (Some true)). Qed.
