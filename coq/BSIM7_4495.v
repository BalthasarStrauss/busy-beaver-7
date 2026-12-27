(* BSIM7_4495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8896786074535 ops=34308212 p=12 *)
Lemma bsim_4495_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LF_1RA0LG_1RA1LC_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34308228). vm_cast_no_check (eq_refl (Some true)). Qed.
