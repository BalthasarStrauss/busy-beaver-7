(* BSIM7_063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 63) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069889330121040 ops=385773990 p=12 *)
Lemma bsim_063_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385774006). vm_cast_no_check (eq_refl (Some true)). Qed.
