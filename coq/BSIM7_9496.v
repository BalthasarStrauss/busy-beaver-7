(* BSIM7_9496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=425992756297 ops=42587253 p=9 *)
Lemma bsim_9496_00 : halts (TM_from_str "1RB0LE_1RC1LF_1LD0RE_1LB0LE_0RA1RF_1LG0LD_---1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 42587269). vm_cast_no_check (eq_refl (Some true)). Qed.
