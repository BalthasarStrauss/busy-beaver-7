(* BSIM7_2464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16303093088 ops=16647056 p=12 *)
Lemma bsim_2464_00 : halts (TM_from_str "1RB1LA_1LC0RG_0RE0LD_1LE0LF_0LF---_1LA0LB_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16647072). vm_cast_no_check (eq_refl (Some true)). Qed.
