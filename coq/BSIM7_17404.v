(* BSIM7_17404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27366270062837 ops=22563202 p=12 *)
Lemma bsim_17404_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_0LA0RA_1LD0LF_1LG---_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22563218). vm_cast_no_check (eq_refl (Some true)). Qed.
