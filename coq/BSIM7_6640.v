(* BSIM7_6640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121340744930 ops=38172642 p=12 *)
Lemma bsim_6640_00 : halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_0RE0LA_0LC1LE_1RG0RE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38172658). vm_cast_no_check (eq_refl (Some true)). Qed.
