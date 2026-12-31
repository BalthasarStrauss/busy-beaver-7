(* BSIM7_16614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19042661864 ops=22469691 p=5 *)
Lemma bsim_16614_00 : halts (TM_from_str "1RB1RG_0RC0RG_1LD0RE_0LE---_1LF0RD_0RB0LG_1RA0LF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 22469707). vm_cast_no_check (eq_refl (Some true)). Qed.
