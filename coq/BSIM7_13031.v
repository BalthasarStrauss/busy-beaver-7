(* BSIM7_13031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76710399644107 ops=29288778 p=12 *)
Lemma bsim_13031_00 : halts (TM_from_str "1RB0RE_0LC0RG_1LF0LD_1RE1LC_1RA1RD_---0LA_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29288794). vm_cast_no_check (eq_refl (Some true)). Qed.
