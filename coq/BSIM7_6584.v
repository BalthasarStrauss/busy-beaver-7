(* BSIM7_6584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50304567870606 ops=33847975 p=12 *)
Lemma bsim_6584_00 : halts (TM_from_str "1RB0RC_1LC1RE_1RA1LD_0LC1LD_1RF0LA_---1RG_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33847991). vm_cast_no_check (eq_refl (Some true)). Qed.
