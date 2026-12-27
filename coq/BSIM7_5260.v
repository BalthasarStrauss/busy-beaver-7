(* BSIM7_5260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54709032010338 ops=29131865 p=9 *)
Lemma bsim_5260_00 : halts (TM_from_str "1RB---_0RC1RE_1RD0RA_1LE1LF_1RB0LD_0RG0LF_0LE1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29131881). vm_cast_no_check (eq_refl (Some true)). Qed.
