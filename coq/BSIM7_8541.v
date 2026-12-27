(* BSIM7_8541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70331886890 ops=22429152 p=12 *)
Lemma bsim_8541_00 : halts (TM_from_str "1RB0RA_1LC0LD_1RD1LD_0LB0RE_1RA1LF_0LE1LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22429168). vm_cast_no_check (eq_refl (Some true)). Qed.
