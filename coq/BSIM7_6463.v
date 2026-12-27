(* BSIM7_6463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139117622483 ops=31468495 p=12 *)
Lemma bsim_6463_00 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0LD_0LE1LF_1RA1RE_1LA0LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31468511). vm_cast_no_check (eq_refl (Some true)). Qed.
