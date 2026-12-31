(* BSIM7_17502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618455702490 ops=24575358 p=8 *)
Lemma bsim_17502_00 : halts (TM_from_str "1RB0RA_0LC0RE_1LE0LD_1LC1LG_0RF1LD_0RA1RA_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24575374). vm_cast_no_check (eq_refl (Some true)). Qed.
