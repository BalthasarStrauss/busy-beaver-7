(* BSIM7_16589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546845421858 ops=22330014 p=12 *)
Lemma bsim_16589_00 : halts (TM_from_str "1RB0LD_0RC1RE_0LD0RF_1LA1LD_1RB0RA_1RB0RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22330030). vm_cast_no_check (eq_refl (Some true)). Qed.
