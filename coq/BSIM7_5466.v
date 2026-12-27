(* BSIM7_5466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18560004693 ops=34638357 p=12 *)
Lemma bsim_5466_00 : halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LA0LF_1RA1RG_1LE1RB_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34638373). vm_cast_no_check (eq_refl (Some true)). Qed.
