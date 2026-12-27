(* BSIM7_6126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22293682248 ops=25446187 p=6 *)
Lemma bsim_6126_00 : halts (TM_from_str "1RB---_0LC1RE_1RA1LD_1RB0LG_0RF0RA_1LB1RD_0RF0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25446203). vm_cast_no_check (eq_refl (Some true)). Qed.
