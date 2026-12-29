(* BSIM7_1857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2600977861998 ops=6504368 p=10 *)
Lemma bsim_1857_00 : halts (TM_from_str "1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB0RE_0RE1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 6504384). vm_cast_no_check (eq_refl (Some true)). Qed.
