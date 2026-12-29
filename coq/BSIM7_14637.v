(* BSIM7_14637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8087310564019 ops=25578036 p=6 *)
Lemma bsim_14637_00 : halts (TM_from_str "1RB0RE_0LC0RA_1RA1LD_0LE1LC_0RF0LG_1LA---_1RC0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25578052). vm_cast_no_check (eq_refl (Some true)). Qed.
