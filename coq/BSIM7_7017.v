(* BSIM7_7017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112765825880 ops=31610923 p=8 *)
Lemma bsim_7017_00 : halts (TM_from_str "1RB0LD_1RC1RE_0LD0RE_0LG1LE_0RA0LF_1LC---_1LA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31610939). vm_cast_no_check (eq_refl (Some true)). Qed.
