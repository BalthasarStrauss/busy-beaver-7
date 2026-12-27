(* BSIM7_8374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150219309986600 ops=39364663 p=10 *)
Lemma bsim_8374_00 : halts (TM_from_str "1RB1LG_1RC0LA_1LD0RG_---0LE_1RF0LE_1LA0RA_1RF1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39364679). vm_cast_no_check (eq_refl (Some true)). Qed.
