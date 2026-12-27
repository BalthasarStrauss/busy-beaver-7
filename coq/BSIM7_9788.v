(* BSIM7_9788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72075127376658 ops=42879503 p=12 *)
Lemma bsim_9788_00 : halts (TM_from_str "1RB0RE_0RC1RA_0LD0RG_1LE1LD_1RF0LD_---1RA_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42879519). vm_cast_no_check (eq_refl (Some true)). Qed.
