(* BSIM7_9689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53707743363072 ops=33999133 p=12 *)
Lemma bsim_9689_00 : halts (TM_from_str "1RB0RF_1RC1LD_0LB---_1RA0LE_1LD1LG_0RD1RE_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33999149). vm_cast_no_check (eq_refl (Some true)). Qed.
